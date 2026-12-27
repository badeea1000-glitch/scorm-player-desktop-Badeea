'use strict';

const {
    app,
    BrowserWindow,
    dialog,
    ipcMain,
    session
} = require('electron');

const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const http = require('node:http');

const AdmZip = require('adm-zip');
const { XMLParser, XMLValidator } = require('fast-xml-parser');

const APP_NAME = 'SCORM Desktop Player Badeea';

const MAX_FILES = 10000;
const MAX_SIZE = 1024 * 1024 * 1024;
const MAX_ZIP_SIZE = 1024 * 1024 * 1024;
const MAX_MANIFEST_SIZE = 5 * 1024 * 1024;

let mainWindow = null;
let contentWindow = null;
let activePackage = null;
let pendingPackage = null;
let openingPackage = false;
let quitting = false;

const mimeTypes = {
    '.html': 'text/html; charset=utf-8',
    '.htm': 'text/html; charset=utf-8',
    '.css': 'text/css; charset=utf-8',
    '.js': 'text/javascript; charset=utf-8',
    '.mjs': 'text/javascript; charset=utf-8',
    '.json': 'application/json; charset=utf-8',
    '.xml': 'application/xml; charset=utf-8',
    '.txt': 'text/plain; charset=utf-8',

    '.png': 'image/png',
    '.jpg': 'image/jpeg',
    '.jpeg': 'image/jpeg',
    '.gif': 'image/gif',
    '.svg': 'image/svg+xml',
    '.webp': 'image/webp',
    '.ico': 'image/x-icon',

    '.mp4': 'video/mp4',
    '.webm': 'video/webm',
    '.ogv': 'video/ogg',

    '.mp3': 'audio/mpeg',
    '.wav': 'audio/wav',
    '.ogg': 'audio/ogg',
    '.m4a': 'audio/mp4',

    '.woff': 'font/woff',
    '.woff2': 'font/woff2',
    '.ttf': 'font/ttf',
    '.otf': 'font/otf',

    '.pdf': 'application/pdf',
    '.wasm': 'application/wasm'
};

// ==================================================
// أدوات مساعدة
// ==================================================

function isInside(root, target) {
    const relative = path.relative(root, target);

    return (
        relative === '' ||
        (
            relative !== '..' &&
            !relative.startsWith('..' + path.sep) &&
            !path.isAbsolute(relative)
        )
    );
}

function normalizeZipPath(value) {
    if (typeof value !== 'string') {
        throw new Error('اسم ملف غير صالح داخل الحزمة.');
    }

    const name = value.replace(/\\/g, '/');

    if (
        !name ||
        name.includes('\0') ||
        name.startsWith('/') ||
        /^[a-zA-Z]:/.test(name)
    ) {
        throw new Error(`مسار غير آمن: ${name}`);
    }

    const parts = name.split('/');

    if (
        parts.some(part =>
            part === '..' ||
            part === '.' ||
            part.includes(':')
        )
    ) {
        throw new Error(`مسار غير آمن: ${name}`);
    }

    return name;
}

function normalizeLaunchPath(value) {
    if (typeof value !== 'string' || !value.trim()) {
        throw new Error('ملف التشغيل غير محدد في XML.');
    }

    const launch = value.trim().replace(/\\/g, '/');

    if (
        launch.startsWith('/') ||
        /^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(launch) ||
        launch.startsWith('//')
    ) {
        throw new Error('مسار ملف التشغيل غير مسموح.');
    }

    const filePart = launch.split(/[?#]/)[0];

    let decoded;

    try {
        decoded = decodeURIComponent(filePart);
    } catch {
        throw new Error('ترميز مسار التشغيل غير صالح.');
    }

    return normalizeZipPath(decoded);
}

function removeFolder(folder) {
    if (!folder) return;

    try {
        fs.rmSync(folder, {
            recursive: true,
            force: true,
            maxRetries: 3,
            retryDelay: 200
        });
    } catch (error) {
        console.error('Temporary folder cleanup:', error.message);
    }
}

function closeServer(server) {
    return new Promise(resolve => {
        if (!server || !server.listening) {
            resolve();
            return;
        }

        server.close(() => resolve());

        server.closeIdleConnections?.();
        server.closeAllConnections?.();
    });
}

function canUseScormMicrophone(
    webContents,
    permission,
    requestingOrigin,
    mediaTypes
) {
    if (
        permission !== 'media' ||
        !Array.isArray(mediaTypes) ||
        !mediaTypes.includes('audio') ||
        mediaTypes.includes('video')
    ) {
        return false;
    }

    return [activePackage, pendingPackage].some(
        packageInfo =>
            packageInfo &&
            packageInfo.webContents === webContents &&
            packageInfo.origin === requestingOrigin
    );
}

// ==================================================
// فحص ZIP
// ==================================================

function validateZip(zip) {
    const entries = zip.getEntries();

    if (!entries.length) {
        throw new Error('ملف ZIP فارغ.');
    }

    if (entries.length > MAX_FILES) {
        throw new Error('الحزمة تحتوي على عدد ملفات يتجاوز الحد المسموح.');
    }

    let totalSize = 0;

    const names = new Set();

    for (const entry of entries) {
        const name = normalizeZipPath(entry.entryName);

        const normalizedName = name.toLowerCase();

        if (names.has(normalizedName)) {
            throw new Error(`اسم ملف مكرر: ${name}`);
        }

        names.add(normalizedName);

        const size = entry.header.size;

        if (!Number.isSafeInteger(size) || size < 0) {
            throw new Error(`حجم ملف غير صالح: ${name}`);
        }

        totalSize += size;

        if (totalSize > MAX_SIZE) {
            throw new Error(
                'حجم الملفات بعد فك الضغط يتجاوز 1GB.'
            );
        }

        // رفض الروابط الرمزية في أرشيفات ZIP
        const unixMode = (entry.header.attr >>> 16) & 0xffff;
        const fileType = unixMode & 0xf000;

        if (fileType === 0xa000) {
            throw new Error(
                `الحزمة تحتوي على رابط رمزي غير مسموح: ${name}`
            );
        }

        if (
            fileType !== 0 &&
            fileType !== 0x8000 &&
            fileType !== 0x4000
        ) {
            throw new Error(
                `نوع ملف غير مدعوم داخل الحزمة: ${name}`
            );
        }
    }

    return entries;
}

// ==================================================
// قراءة imsmanifest.xml
// ==================================================

function localName(name) {
    return String(name).split(':').pop();
}

function findChild(object, name) {
    if (!object || typeof object !== 'object') {
        return undefined;
    }

    const key = Object.keys(object).find(
        item => localName(item) === name
    );

    return key ? object[key] : undefined;
}

function asArray(value) {
    if (value === undefined || value === null) {
        return [];
    }

    return Array.isArray(value) ? value : [value];
}

function getLaunchFile(xml) {
    const validation = XMLValidator.validate(xml);

    if (validation !== true) {
        throw new Error(
            'ملف imsmanifest.xml يحتوي على XML غير صالح.'
        );
    }

    const parser = new XMLParser({
        ignoreAttributes: false,
        attributeNamePrefix: '@_',
        removeNSPrefix: false,
        parseAttributeValue: false,
        trimValues: true
    });

    const document = parser.parse(xml);

    const manifest = findChild(document, 'manifest');

    if (!manifest) {
        throw new Error(
            'لم يتم العثور على عنصر manifest داخل XML.'
        );
    }

    const resourcesNode = findChild(manifest, 'resources');

    const resources = asArray(
        findChild(resourcesNode, 'resource')
    );

    if (!resources.length) {
        throw new Error(
            'لم يتم العثور على موارد داخل ملف XML.'
        );
    }

    // محاولة تحديد المورد المشار إليه في تنظيم المقرر
    const organizationsNode = findChild(
        manifest,
        'organizations'
    );

    const organizations = asArray(
        findChild(organizationsNode, 'organization')
    );

    const defaultOrganization =
        organizationsNode?.['@_default'];

    const organization =
        organizations.find(
            org => org['@_identifier'] === defaultOrganization
        ) || organizations[0];

    function findItemReference(node) {
        if (!node || typeof node !== 'object') {
            return null;
        }

        if (node['@_identifierref']) {
            return node['@_identifierref'];
        }

        for (const item of asArray(findChild(node, 'item'))) {
            const found = findItemReference(item);

            if (found) return found;
        }

        return null;
    }

    const resourceId = findItemReference(organization);

    let resource = resources.find(
        item => item['@_identifier'] === resourceId
    );

    if (!resource) {
        resource = resources.find(item => {
            return Object.keys(item).some(key => {
                return (
                    localName(key) === 'scormtype' &&
                    String(item[key]).toLowerCase() === 'sco'
                );
            });
        });
    }

    if (!resource) {
        resource = resources.find(item => item['@_href']);
    }

    if (!resource) {
        throw new Error(
            'لم يتم العثور على مورد قابل للتشغيل.'
        );
    }

    const href = resource['@_href'];

    if (!href) {
        throw new Error(
            'المورد المحدد لا يحتوي على href.'
        );
    }

    return normalizeLaunchPath(href);
}

// ==================================================
// استخراج الحزمة
// ==================================================

function extractPackage(zip, entries, folder) {
    let extractedSize = 0;

    for (const entry of entries) {
        const name = normalizeZipPath(entry.entryName);

        const destination = path.resolve(
            folder,
            ...name.split('/').filter(Boolean)
        );

        if (!isInside(folder, destination)) {
            throw new Error(
                `محاولة استخراج خارج المجلد: ${name}`
            );
        }

        if (entry.isDirectory) {
            fs.mkdirSync(destination, {
                recursive: true
            });

            continue;
        }

        const data = entry.getData();

        extractedSize += data.length;

        if (extractedSize > MAX_SIZE) {
            throw new Error(
                'حجم البيانات المستخرجة يتجاوز الحد المسموح.'
            );
        }

        fs.mkdirSync(path.dirname(destination), {
            recursive: true
        });

        fs.writeFileSync(destination, data, {
            flag: 'wx'
        });
    }
}

// ==================================================
// خادم HTTP محلي
// ==================================================

function startServer(folder) {
    return new Promise((resolve, reject) => {
        const localServer = http.createServer((req, res) => {
            try {
                if (
                    req.method !== 'GET' &&
                    req.method !== 'HEAD'
                ) {
                    res.writeHead(405, {
                        Allow: 'GET, HEAD'
                    });

                    res.end();
                    return;
                }

                const requestUrl = new URL(
                    req.url,
                    'http://127.0.0.1'
                );

                let pathname;

                try {
                    pathname = decodeURIComponent(
                        requestUrl.pathname
                    );
                } catch {
                    res.writeHead(400);
                    res.end('Bad request');
                    return;
                }

                if (
                    pathname.includes('\0') ||
                    pathname.includes('\\')
                ) {
                    res.writeHead(403);
                    res.end('Forbidden');
                    return;
                }

                const filePath = path.resolve(
                    folder,
                    '.' + pathname
                );

                if (!isInside(folder, filePath)) {
                    res.writeHead(403);
                    res.end('Forbidden');
                    return;
                }

                fs.stat(filePath, (error, stats) => {
                    if (error || !stats.isFile()) {
                        res.writeHead(404);
                        res.end('File not found');
                        return;
                    }

                    const ext = path.extname(
                        filePath
                    ).toLowerCase();

                    const mime =
                        mimeTypes[ext] ||
                        'application/octet-stream';

                    const total = stats.size;

                    const headers = {
                        'Content-Type': mime,
                        'Cache-Control': 'no-store',
                        'Accept-Ranges': 'bytes',
                        'X-Content-Type-Options': 'nosniff'
                    };

                    let start = 0;
                    let end = total - 1;
                    let statusCode = 200;

                    const range = req.headers.range;

                    if (range) {
                        const match = /^bytes=(\d*)-(\d*)$/.exec(
                            range.trim()
                        );

                        if (!match || total === 0) {
                            res.writeHead(416, {
                                'Content-Range': `bytes */${total}`
                            });

                            res.end();
                            return;
                        }

                        const first = match[1];
                        const last = match[2];

                        if (!first && !last) {
                            res.writeHead(416, {
                                'Content-Range': `bytes */${total}`
                            });

                            res.end();
                            return;
                        }

                        if (!first) {
                            const suffix = Number(last);

                            if (
                                !Number.isSafeInteger(suffix) ||
                                suffix <= 0
                            ) {
                                res.writeHead(416, {
                                    'Content-Range': `bytes */${total}`
                                });

                                res.end();
                                return;
                            }

                            start = Math.max(
                                total - suffix,
                                0
                            );

                        } else {
                            start = Number(first);

                            if (last) {
                                end = Number(last);
                            }
                        }

                        if (
                            !Number.isSafeInteger(start) ||
                            !Number.isSafeInteger(end) ||
                            start >= total ||
                            start > end
                        ) {
                            res.writeHead(416, {
                                'Content-Range': `bytes */${total}`
                            });

                            res.end();
                            return;
                        }

                        end = Math.min(end, total - 1);

                        statusCode = 206;

                        headers['Content-Range'] =
                            `bytes ${start}-${end}/${total}`;
                    }

                    headers['Content-Length'] =
                        statusCode === 206
                            ? end - start + 1
                            : total;

                    res.writeHead(statusCode, headers);

                    if (req.method === 'HEAD' || total === 0) {
                        res.end();
                        return;
                    }

                    const stream = fs.createReadStream(
                        filePath,
                        {
                            start,
                            end
                        }
                    );

                    stream.on('error', error => {
                        console.error(
                            'File streaming error:',
                            error.message
                        );

                        res.destroy(error);
                    });

                    stream.pipe(res);
                });

            } catch (error) {
                console.error(
                    'HTTP server error:',
                    error.message
                );

                if (!res.headersSent) {
                    res.writeHead(400);
                    res.end('Bad request');
                } else {
                    res.destroy();
                }
            }
        });

        localServer.once('error', reject);

        localServer.listen(
            0,
            '127.0.0.1',
            () => {
                localServer.removeListener(
                    'error',
                    reject
                );

                const address = localServer.address();

                resolve({
                    server: localServer,
                    baseUrl:
                        `http://127.0.0.1:${address.port}`
                });
            }
        );
    });
}

// ==================================================
// إدارة الحزمة الحالية
// ==================================================

async function closeActivePackage() {
    if (
        contentWindow &&
        !contentWindow.isDestroyed()
    ) {
        contentWindow.destroy();
    }

    contentWindow = null;

    if (!activePackage) {
        return;
    }

    const oldPackage = activePackage;

    activePackage = null;

    await closeServer(oldPackage.server);

    removeFolder(oldPackage.folder);
}

// ==================================================
// فتح حزمة SCORM
// ==================================================

async function openScorm() {
    if (openingPackage || quitting) {
        return null;
    }

    openingPackage = true;

    let newFolder = null;
    let newServer = null;
    let newWindow = null;

    try {
        const result = await dialog.showOpenDialog(
            mainWindow,
            {
                title: 'Select SCORM ZIP Package',
                properties: ['openFile'],
                filters: [
                    {
                        name: 'SCORM ZIP Files',
                        extensions: ['zip']
                    }
                ]
            }
        );

        if (
            result.canceled ||
            result.filePaths.length === 0
        ) {
            return null;
        }

        const zipPath = result.filePaths[0];

        const zipStats = fs.statSync(zipPath);

        if (zipStats.size > MAX_ZIP_SIZE) {
            throw new Error(
                'حجم ملف ZIP يتجاوز الحد المسموح.'
            );
        }

        const zip = new AdmZip(zipPath);

        const entries = validateZip(zip);

        const manifestEntry = entries.find(
            entry =>
                entry.entryName.replace(/\\/g, '/')
                    .toLowerCase() === 'imsmanifest.xml'
        );

        if (!manifestEntry) {
            throw new Error(
                'لم يتم العثور على imsmanifest.xml في جذر الحزمة.'
            );
        }

        if (
            manifestEntry.header.size >
            MAX_MANIFEST_SIZE
        ) {
            throw new Error(
                'حجم ملف imsmanifest.xml كبير جدًا.'
            );
        }

        const xml = manifestEntry
            .getData()
            .toString('utf8');

        const launchFile = getLaunchFile(xml);

        const launchEntry = entries.find(
            entry =>
                entry.entryName.replace(/\\/g, '/') ===
                launchFile
        );

        if (!launchEntry || launchEntry.isDirectory) {
            throw new Error(
                `ملف التشغيل غير موجود: ${launchFile}`
            );
        }

        // استخراج الملفات إلى مجلد مؤقت
        newFolder = fs.mkdtempSync(
            path.join(
                os.tmpdir(),
                'badeea-scorm-'
            )
        );

        extractPackage(
            zip,
            entries,
            newFolder
        );

        // تشغيل خادم HTTP محلي تلقائيًا
        const serverInfo = await startServer(
            newFolder
        );

        newServer = serverInfo.server;

        const launchUrl =
            serverInfo.baseUrl +
            '/' +
            launchFile
                .split('/')
                .map(encodeURIComponent)
                .join('/');

        // إنشاء نافذة المحتوى
        newWindow = new BrowserWindow({
            width: 1200,
            height: 800,
            minWidth: 700,
            minHeight: 500,
            show: false,
            title: 'SCORM Content - Badeea',

            webPreferences: {
                nodeIntegration: false,
                contextIsolation: true,
                sandbox: true,
                webSecurity: true
            }
        });

        // منع انتقال المحتوى إلى ملفات الجهاز
        newWindow.webContents.on(
            'will-navigate',
            (event, navigationUrl) => {
                try {
                    const target = new URL(navigationUrl);
                    const base = new URL(
                        serverInfo.baseUrl
                    );

                    if (
                        target.origin !== base.origin
                    ) {
                        event.preventDefault();
                    }

                } catch {
                    event.preventDefault();
                }
            }
        );

        newWindow.webContents.setWindowOpenHandler(
            () => ({
                action: 'deny'
            })
        );

        const packageInfo = {
            folder: newFolder,
            server: newServer,
            origin: new URL(serverInfo.baseUrl).origin,
            webContents: newWindow.webContents
        };

        pendingPackage = packageInfo;

        await newWindow.loadURL(launchUrl);

        // لا نستبدل الحزمة القديمة إلا بعد نجاح التحميل
        await closeActivePackage();

        activePackage = packageInfo;
        pendingPackage = null;

        contentWindow = newWindow;

        newFolder = null;
        newServer = null;
        newWindow = null;

        contentWindow.show();

        return path.basename(zipPath);

    } catch (error) {
        console.error(
            'SCORM loading error:',
            error
        );

        pendingPackage = null;

        if (newWindow && !newWindow.isDestroyed()) {
            newWindow.destroy();
        }

        if (newServer) {
            await closeServer(newServer);
        }

        if (newFolder) {
            removeFolder(newFolder);
        }

        dialog.showErrorBox(
            'SCORM Player Error',
            error.message
        );

        return null;

    } finally {
        openingPackage = false;
    }
}

// ==================================================
// النافذة الرئيسية
// ==================================================

function createWindow() {
    mainWindow = new BrowserWindow({
        width: 1100,
        height: 750,
        minWidth: 800,
        minHeight: 550,

        title: APP_NAME,

        webPreferences: {
            preload: path.join(
                __dirname,
                'preload.js'
            ),

            nodeIntegration: false,
            contextIsolation: true,
            sandbox: true,
            webSecurity: true
        }
    });

    mainWindow.loadFile(
        path.join(
            __dirname,
            'index.html'
        )
    );
}

// ==================================================
// تشغيل Electron
// ==================================================

app.whenReady().then(() => {
    ipcMain.handle(
        'select-scorm',
        openScorm
    );

    // منع الأذونات افتراضيًا باستثناء ميكروفون محتوى SCORM المحلي
    session.defaultSession.setPermissionRequestHandler(
        (webContents, permission, callback, details) => {
            let requestingOrigin = null;

            try {
                requestingOrigin = new URL(
                    details.requestingUrl
                ).origin;
            } catch {
                callback(false);
                return;
            }

            callback(
                canUseScormMicrophone(
                    webContents,
                    permission,
                    requestingOrigin,
                    details && details.mediaTypes
                )
            );
        }
    );

    session.defaultSession.setPermissionCheckHandler(
        (webContents, permission, requestingOrigin, details) =>
            canUseScormMicrophone(
                webContents,
                permission,
                requestingOrigin,
                details && details.mediaTypes
            )
    );

    createWindow();

    app.on('activate', () => {
        if (
            BrowserWindow.getAllWindows().length === 0
        ) {
            createWindow();
        }
    });
});

// ==================================================
// إغلاق البرنامج
// ==================================================

app.on('window-all-closed', () => {
    app.quit();
});

app.on('before-quit', event => {
    if (quitting) return;

    event.preventDefault();

    quitting = true;

    closeActivePackage()
        .catch(error => {
            console.error(
                'Shutdown error:',
                error
            );
        })
        .finally(() => {
            app.quit();
        });
});
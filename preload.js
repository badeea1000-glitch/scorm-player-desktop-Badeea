const { contextBridge, ipcRenderer } = require('electron');

contextBridge.exposeInMainWorld('scormAPI', {
    selectFile: () => ipcRenderer.invoke('select-scorm')
});
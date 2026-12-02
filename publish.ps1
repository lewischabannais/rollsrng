# Publish the latest Roll for Luck update to GitHub.
#
#   powershell -ExecutionPolicy Bypass -File .\publish.ps1
#   .\publish.ps1 -Message "Add new color schemes"
#
# The local save and the owner password are ignored by .gitignore and are
# checked again here before anything can be committed.

param(
    [string]$Message = ""
)

$ErrorActionPreference = "Stop"
$repo = "rollsrng"
$branch = "main"
$root = Split-Path -Parent $PSCommandPath
Set-Location $root

function Find-Git {
    $cmd = Get-Command git -ErrorAction SilentlyContinue
    if ($cmd) { return $cmd.Source }
    foreach ($candidate in @(
        "C:\Program Files\Git\cmd\git.exe",
        "C:\Program Files (x86)\Git\cmd\git.exe",
        "$env:LOCALAPPDATA\Programs\Git\cmd\git.exe"
    )) {
        if (Test-Path $candidate) { return $candidate }
    }
    throw "Git was not found. Install Git first."
}

$git = Find-Git

if (-not (Test-Path (Join-Path $root ".git"))) {
    Write-Host "Initializing a new Git repository..."
    & $git init -b $branch | Out-Null
}

# Never publish the private files.
$privateFiles = @(
    "roll_for_luck_save.json",
    "roll_for_luck_owner_password.txt"
)
foreach ($file in $privateFiles) {
    if (Test-Path (Join-Path $root $file)) {
        & $git check-ignore -q -- $file
        if ($LASTEXITCODE -ne 0) {
            throw "'$file' is not ignored. Fix .gitignore before publishing."
        }
    }
}
$tracked = @(& $git ls-files)
if ($tracked -match '(^|/)roll_for_luck_owner_password\.txt$' -or
    $tracked -match '(^|/)roll_for_luck_save\.json$') {
    throw "A private save or owner password file is already tracked by Git. Remove it from the index first."
}

if (-not (& $git config user.name)) {
    & $git config user.name "Roll for Luck"
}
if (-not (& $git config user.email)) {
    & $git config user.email "roll-for-luck@users.noreply.github.com"
}

& $git add -A
$changes = @(& $git status --porcelain)
if ($changes.Count -eq 0) {
    Write-Host "No file changes to commit."
} else {
    if (-not $Message) {
        $Message = "Update Roll for Luck - " + (Get-Date -Format "yyyy-MM-dd HH:mm")
    }
    & $git commit -m $Message
}

$hasOrigin = @(& $git remote) -contains "origin"
if (-not $hasOrigin) {
    # First-time setup. Git Credential Manager can normally push once the
    # repository exists; create it with GitHub CLI when available.
    $gh = Get-Command gh -ErrorAction SilentlyContinue
    if (-not $gh) {
        $candidate = "$env:LOCALAPPDATA\Programs\gh\gh.exe"
        if (Test-Path $candidate) { $gh = Get-Item $candidate }
    }
    if (-not $gh) {
        throw "No 'origin' remote. Install GitHub CLI (gh), run 'gh auth login', then retry."
    }
    $owner = (& $gh.Source api user --jq .login).Trim()
    & $gh.Source repo view "$owner/$repo" *> $null
    if ($LASTEXITCODE -ne 0) {
        & $gh.Source repo create "$owner/$repo" --public --source $root --remote origin --push
        if ($LASTEXITCODE -ne 0) { throw "Could not create the GitHub repository." }
        Write-Host "Published to https://github.com/$owner/$repo" -ForegroundColor Green
        return
    }
    & $git remote add origin "https://github.com/$owner/$repo.git"
}

& $git push -u origin $branch
if ($LASTEXITCODE -ne 0) {
    throw "Git push failed. Run 'gh auth login' if Git Credential Manager cannot sign in."
}
$remote = (& $git remote get-url origin).Trim()
Write-Host "Published: $remote" -ForegroundColor Green

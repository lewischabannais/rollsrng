# Publish the latest Roll for Luck update to GitHub.
# Requires Git and (for the first upload / automatic repo creation) GitHub CLI.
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

function Require-Command {
    param([string]$Name)
    if (-not (Get-Command $Name -ErrorAction SilentlyContinue)) {
        throw "Required command '$Name' was not found. Install it first."
    }
}

Require-Command git
$hasGh = [bool](Get-Command gh -ErrorAction SilentlyContinue)

if (-not (Test-Path (Join-Path $root ".git"))) {
    Write-Host "Initializing a new Git repository..."
    git init -b $branch | Out-Null
}

# Never publish the private files. .gitignore should handle this, but verify
# both the working tree and what Git is already tracking.
$privateFiles = @(
    "roll_for_luck_save.json",
    "roll_for_luck_owner_password.txt"
)
foreach ($file in $privateFiles) {
    if (Test-Path (Join-Path $root $file)) {
        git check-ignore -q -- $file
        if ($LASTEXITCODE -ne 0) {
            throw "'$file' is not ignored. Fix .gitignore before publishing."
        }
    }
}
$tracked = @(git ls-files)
if ($tracked -match '(^|/)roll_for_luck_owner_password\.txt$' -or
    $tracked -match '(^|/)roll_for_luck_save\.json$') {
    throw "A private save or owner password file is already tracked by Git. Remove it from the index first."
}

if (-not (git config user.name)) {
    git config user.name "Roll for Luck"
}
if (-not (git config user.email)) {
    git config user.email "roll-for-luck@users.noreply.github.com"
}

git add -A
$changes = @(git status --porcelain)
if ($changes.Count -eq 0) {
    Write-Host "No file changes to commit."
} else {
    if (-not $Message) {
        $Message = "Update Roll for Luck - " + (Get-Date -Format "yyyy-MM-dd HH:mm")
    }
    git commit -m $Message
}

$owner = $null
if ($hasGh) {
    gh auth status *> $null
    if ($LASTEXITCODE -ne 0) {
        throw "GitHub CLI is not logged in. Run: gh auth login"
    }
    $owner = (gh api user --jq .login).Trim()
    gh repo view "$owner/$repo" *> $null
    if ($LASTEXITCODE -ne 0) {
        Write-Host "Creating GitHub repository '$owner/$repo'..."
        gh repo create "$owner/$repo" --public --source $root --remote origin --push
        if ($LASTEXITCODE -ne 0) {
            throw "Could not create the GitHub repository."
        }
    } else {
        $remotes = @(git remote)
        if ($remotes -notcontains "origin") {
            git remote add origin "https://github.com/$owner/$repo.git"
        }
    }
} else {
    Write-Host "GitHub CLI is not installed. Trying an existing 'origin' remote..." -ForegroundColor Yellow
    $remotes = @(git remote)
    if ($remotes -notcontains "origin") {
        throw "Install GitHub CLI (gh) and run 'gh auth login', or add an 'origin' remote."
    }
}

git push -u origin $branch
if ($LASTEXITCODE -ne 0) {
    throw "Git push failed."
}
Write-Host "Published to https://github.com/$owner/$repo" -ForegroundColor Green

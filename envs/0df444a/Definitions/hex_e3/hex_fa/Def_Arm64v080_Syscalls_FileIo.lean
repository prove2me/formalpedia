-- Prove2me | Definitions.hex_e3.hex_fa.Def_Arm64v080_Syscalls_FileIo
-- name    : Arm64v080_Syscalls_FileIo
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:10:07.425941+00:00
-- url     : https://prove2.me/theorems/e3fa9fde-beeb-59c0-895a-91aad0f6dda1
-- title:
--   Arm64.Trusted.Syscalls.FileIo (v0.80.0) — File-System and File-Descriptor Syscalls
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/FileIo.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/FileIo.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/FileIo.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/FileIo.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/FileIo.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
public import Definitions.hex_fa.hex_58.Def_Arm64v080_Syscalls_Stdio
public import Definitions.hex_e7.hex_14.Def_Arm64v080_Syscalls_Fs_ReadWrite
public import Definitions.hex_e2.hex_31.Def_Arm64v080_Syscalls_Fs_Open
public import Definitions.hex_d1.hex_46.Def_Arm64v080_Syscalls_Fs_Stat
public import Definitions.hex_85.hex_a9.Def_Arm64v080_Syscalls_Fs_Fcntl
public import Definitions.hex_d8.hex_27.Def_Arm64v080_Syscalls_Fs_Ioctl

/-!
# File-System and File-Descriptor Syscalls

Re-exports `Arm64.Trusted.Syscalls.Fs.{ReadWrite,Open,Stat,Fcntl,Ioctl}` and bundles their
handlers with `Stdio` into `Syscall.fileIoOnlyTable`, `Syscall.fileIoTable`, and `Syscall.fileIo`.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Dispatch entries specific to file-descriptor and path operations (excluding `Stdio`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_FCNTL, SvcRel.ofFn execFcntl),
   (SYS_IOCTL, SvcRel.ofFn execIoctl),
   (SYS_OPENAT, SvcRel.ofFn execOpenat),
   (SYS_CLOSE, SvcRel.ofFn execClose),
   (SYS_LSEEK, SvcRel.ofFn execLseek),
   (SYS_PREAD64, SvcRel.ofFn execPread64),
   (SYS_FSTAT, SvcRel.ofFn execFstat)]

/-- Dispatch table for stream + file I/O (`Stdio` plus `fcntl`, `ioctl`, `openat`, `close`,
    `lseek`, `pread64`, and `fstat`). -/
def fileIoTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable

/-- Bundle permitting standard I/O, process exit, and file-system syscalls (`13` syscalls). -/
def fileIo : SyscallRel := dispatch fileIoTable

end Syscall

end Arm64



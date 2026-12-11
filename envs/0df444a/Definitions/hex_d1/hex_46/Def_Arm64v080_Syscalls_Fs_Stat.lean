-- Prove2me | Definitions.hex_d1.hex_46.Def_Arm64v080_Syscalls_Fs_Stat
-- name    : Arm64v080_Syscalls_Fs_Stat
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:09:16.653473+00:00
-- url     : https://prove2.me/theorems/d1466157-f366-52d7-ae8a-3b12e802272a
-- title:
--   Arm64.Trusted.Syscalls.Fs.Stat (v0.80.0) — Linux fstat Syscall
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Fs/Stat.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Fs/Stat.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Fs/Stat.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Fs/Stat.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Fs/Stat.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi

/-!
# Linux `fstat` Syscall

Models AArch64 `fstat` (`__NR_fstat = 80`, Linux `fs/stat.c` `newfstat`) and the 128-byte
little-endian `struct stat` layout (`include/uapi/asm-generic/stat.h`).
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `fstat` syscall number (`__NR_fstat = 80`, `include/uapi/asm-generic/unistd.h:229`). -/
def SYS_FSTAT : BitVec 64 := 80#64

/-- Serialize a 128-byte little-endian Linux AArch64 `struct stat`
(`include/uapi/asm-generic/stat.h:24`, `fs/stat.c:405` `cp_new_stat`). Regular files report mode
`0644` (`0x81a4`), `st_nlink = 1`, byte length `st_size`, and 512-byte sector count `st_blocks`;
permission bits are metadata only and permission checks are not modeled. Directory entries
synthesize fixed metadata (`st_mode = 0x41ed` for `0755`, `st_nlink = 2`, `st_size = 0`,
`st_blocks = 0`) independent of directory contents or filesystem. -/
def encodeLinuxStat (e : FsEntry) : List (BitVec 8) :=
  let (mode, nlink, sz, blks) := match e with
    | .file bs => (0x81a4#32, 1#32, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 ((bs.length + 511) / 512))
    | .dir     => (0x41ed#32, 2#32, 0#64, 0#64)
  leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 mode ++ leBytes32 nlink ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
  leBytes64 sz ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 blks ++
  List.replicate 56 0#8

/-- Execute `fstat(fd, statbuf)` (`__NR_fstat = 80`, `fs/stat.c:525` `newfstat`). Models
`.localFile` and `.localDir` descriptors, raising `.Exception` on unmodeled `.stdio` or non-file
descriptors. Validates `fd` before checking `statbuf` write permissions (`EFAULT_RET`, matching
`vfs_fstat` followed by `cp_new_stat`; on loaded process states `[USER_VA_LIMIT, 2 ^ 64)` is
unmapped, so `!s.mem.canWrite statbuf 128` also rejects `access_ok` overflows). -/
def execFstat (s : State) : State :=
  let rawFd   := s.readReg32 Reg.x0
  let statbuf := s.readReg64 Reg.x1
  withOpenFd s rawFd fun _ desc =>
    if desc.kind != .localFile && desc.kind != .localDir then
      s.setStatus (.Exception "unmodeled non-file fd")
    else
      let entry := if desc.kind == .localDir then .dir else (s.fs.files desc.path).getD (.file [])
      if !s.mem.canWrite statbuf 128 then
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else ((s.setMem (s.mem.writeBytes statbuf (encodeLinuxStat entry))).writeReg64 Reg.x0 0#64).advancePC

end Arm64



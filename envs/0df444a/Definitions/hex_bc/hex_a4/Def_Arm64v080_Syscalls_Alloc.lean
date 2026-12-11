-- Prove2me | Definitions.hex_bc.hex_a4.Def_Arm64v080_Syscalls_Alloc
-- name    : Arm64v080_Syscalls_Alloc
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:11:27.024092+00:00
-- url     : https://prove2.me/theorems/bca4f5bd-18ce-50fb-ac30-67ba5f199718
-- title:
--   Arm64.Trusted.Syscalls.Alloc (v0.80.0) — Virtual-Memory Allocator Syscalls
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Alloc.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Alloc.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Alloc.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Alloc.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Alloc.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
public import Definitions.hex_9d.hex_fb.Def_Arm64v080_Syscalls_Mm_Mmap
public import Definitions.hex_73.hex_d3.Def_Arm64v080_Syscalls_Mm_Mprotect
public import Definitions.hex_ce.hex_84.Def_Arm64v080_Syscalls_Mm_Mremap
public import Definitions.hex_70.hex_83.Def_Arm64v080_Syscalls_Mm_Madvise

/-!
# Virtual-Memory Allocator Syscalls

Re-exports the Linux `7.3` virtual-memory syscall models and bundles them into
`Syscall.allocTable` and `Syscall.alloc`:
- [`Arm64.Trusted.Syscalls.Mm.Mmap`](Mm/Mmap.lean) (`mm/mmap.c`, `mm/vma.c`: `brk`, `munmap`, `mmap`)
- [`Arm64.Trusted.Syscalls.Mm.Mprotect`](Mm/Mprotect.lean) (`mm/mprotect.c`: `mprotect`)
- [`Arm64.Trusted.Syscalls.Mm.Mremap`](Mm/Mremap.lean) (`mm/mremap.c`: `mremap`)
- [`Arm64.Trusted.Syscalls.Mm.Madvise`](Mm/Madvise.lean) (`mm/madvise.c`: `madvise`)
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Dispatch table for the virtual-memory allocator family (`brk`, `munmap`, `mremap`, `mmap`,
    `mprotect`, `madvise`). -/
def allocTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_BRK, SvcRel.ofFn execBrk),
   (SYS_MUNMAP, SvcRel.ofFn execMunmap),
   (SYS_MREMAP, execMremapRel),
   (SYS_MMAP, execMmapRel),
   (SYS_MPROTECT, SvcRel.ofFn execMprotect),
   (SYS_MADVISE, SvcRel.ofFn execMadvise)]

/-- Bundle permitting virtual-memory allocator syscalls (`6` syscalls). -/
def alloc : SyscallRel := dispatch allocTable

end Syscall

end Arm64



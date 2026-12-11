-- Prove2me | Definitions.hex_73.hex_d3.Def_Arm64v080_Syscalls_Mm_Mprotect
-- name    : Arm64v080_Syscalls_Mm_Mprotect
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:10:47.688656+00:00
-- url     : https://prove2.me/theorems/73d3170b-b143-585e-8a97-9596ac417f1f
-- title:
--   Arm64.Trusted.Syscalls.Mm.Mprotect (v0.80.0) — Linux mprotect Syscall
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Mm/Mprotect.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Mm/Mprotect.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Mm/Mprotect.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Mm/Mprotect.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Mm/Mprotect.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
public import Definitions.hex_9d.hex_fb.Def_Arm64v080_Syscalls_Mm_Mmap

/-!
# Linux `mprotect` Syscall

Defines `SYS_MPROTECT` (`226`), `MMAP_PROT_RX` (`0x5`), and `execMprotect`, modeling Linux 7.3
`do_mprotect_pkey` (`mm/mprotect.c:871`) for `PROT_NONE` and `PROT_READ | PROT_WRITE` on non-frozen
mapped memory and idempotent `PROT_READ | PROT_EXEC` on already-`Perm.rx` executable code pages.
-/

@[expose] public section

namespace Arm64

/-- `mprotect` `prot` argument `PROT_READ | PROT_EXEC` (`0x5`,
    `include/uapi/asm-generic/mman-common.h:10,12`). -/
def MMAP_PROT_RX : BitVec 64 := 0x5#64

/-- Linux AArch64 `mprotect` syscall number (`__NR_mprotect = 226`, `include/uapi/asm-generic/unistd.h:581`, `mm/mprotect.c:1020`). -/
def SYS_MPROTECT : BitVec 64 := 226#64

/-- Minimal `mprotect(addr, len, prot)` (`__NR_mprotect = 226`, `mm/mprotect.c:871` `do_mprotect_pkey`)
    for `PROT_NONE` (`0x0`) and `PROT_READ | PROT_WRITE` (`0x3`) on non-frozen mapped memory, plus
    idempotent `PROT_READ | PROT_EXEC` (`0x5`) on already-`Perm.rx` executable code pages.
    With `size := pageAlignUp len`:
    - `[INTENTIONAL_SCOPE]`: if `prot` is not in `{MMAP_PROT_NONE (0), MMAP_PROT_RW (3),
      MMAP_PROT_RX (5)}`, fails closed with
      `.Exception "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)"`
      (in particular, `PROT_EXEC` without `PROT_READ` fails closed because ARMv8.7+ Linux with
      Enhanced PAN maps `VM_EXEC` to `PAGE_EXECONLY` in `arch/arm64/mm/mmap.c:73-75`, stripping
      user read permission, and `PROT_WRITE | PROT_EXEC` fails closed to preserve W^X);
    - if `addr` is not page-aligned (`addr.toNat % PAGE_SIZE != 0`), returns `-EINVAL`;
    - if `len == 0`, returns `0` without modifying memory (`mm/mprotect.c:891`);
    - if `PAGE_ALIGN(len)` overflows 64 bits or `addr + size` wraps around 64 bits
      (`mm/mprotect.c:895` `if (end <= start) return -ENOMEM`), returns `-ENOMEM`;
    - if `[addr, addr + size)` exceeds the 48-bit user virtual address space
      (`addr.toNat + size > 2 ^ 48`), fails closed with
      `.Exception "mprotect range exceeds user VA space"`;
    - when `prot == MMAP_PROT_RX`:
      - if every byte in `[addr, addr + size)` is already mapped `some Perm.rx`, returns `0`
        without modifying memory or `s.physMemAvail` (matching Linux `mm/mprotect.c` on an `r-x`
        `PT_LOAD` code VMA while preserving `Mem.KeepsFrozen` and W^X);
      - if `[addr, addr + size)` is completely unmapped (`s.mem.canMap addr size`), returns
        `-ENOMEM` without modifying memory (`mm/mprotect.c:916`);
      - if `[addr, addr + size)` mixes mapped and unmapped bytes, fails closed with
        `.Exception "mprotect on partially mapped range"`;
      - otherwise (`[INTENTIONAL_SCOPE]`, range is fully mapped but contains non-`Perm.rx` bytes
        such as `Perm.ro`, `Perm.rw`, or `Perm.protNone`), fails closed with
        `.Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory"`;
    - otherwise (`prot` is `MMAP_PROT_NONE` or `MMAP_PROT_RW`):
      - if `[addr, addr + size)` intersects any frozen byte, fails closed with
        `.Exception "mprotect on frozen memory"`;
      - if `[addr, addr + size)` is completely unmapped (`s.mem.canMap addr size`), returns
        `-ENOMEM` without modifying memory (matching Linux `mm/mprotect.c:916` when no VMA covers
        the range);
      - if `[addr, addr + size)` mixes mapped and unmapped bytes (`!s.mem.allPerm (·.mapped) addr size`
        and `!s.mem.canMap addr size`), fails closed with
        `.Exception "mprotect on partially mapped range"`;
      - otherwise updates the permission of every byte in `[addr, addr + size)` to `Perm.protNone`
        (when `prot == MMAP_PROT_NONE`, with `0` refund to `s.physMemAvail` because `setPermNonFrozen`
        retains resident byte values and Linux `mprotect_fixup` in `mm/mprotect.c:819-820` does not
        un-account resident anonymous pages on write-removal) or `Perm.rw` (when
        `prot == MMAP_PROT_RW`, charging `needed := size - s.mem.countRw addr size` against
        `s.physMemAvail` and transitioning to `ExecStatus.OutOfMemory` if `s.physMemAvail < needed`),
        preserving byte values, and returns `0`. -/
def execMprotect (s : State) : State :=
  let addr := untaggedAddr (s.readReg64 Reg.x0)
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let size := pageAlignUp len
  if prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW && prot != MMAP_PROT_RX then
    s.setStatus
      (.Exception "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)")
  else if addr.toNat % PAGE_SIZE != 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if len == 0 then
    (s.writeReg64 Reg.x0 0#64).advancePC
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64) then
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
  else if !decide (addr.toNat + size ≤ 2 ^ 48) then
    s.setStatus (.Exception "mprotect range exceeds user VA space")
  else if prot == MMAP_PROT_RX then
    if s.mem.allPerm (· == some Perm.rx) addr size then
      (s.writeReg64 Reg.x0 0#64).advancePC
    else if s.mem.canMap addr size then
      (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
    else if !s.mem.allPerm (·.mapped) addr size then
      s.setStatus (.Exception "mprotect on partially mapped range")
    else
      s.setStatus (.Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory")
  else if !s.mem.allPerm (fun p => !p.frozen) addr size then
    s.setStatus (.Exception "mprotect on frozen memory")
  else if !s.mem.allPerm (·.mapped) addr size then
    if s.mem.canMap addr size then
      (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
    else
      s.setStatus (.Exception "mprotect on partially mapped range")
  else
    if prot == MMAP_PROT_NONE then
      ((s.setMem (s.mem.setPermNonFrozen addr size Perm.protNone)).writeReg64 Reg.x0 0#64).advancePC
    else
      let oldRw := s.mem.countRw addr size
      let needed := size - oldRw
      if !decide (needed ≤ s.physMemAvail) then
        s.setStatus .OutOfMemory
      else
        (((s.setMem (s.mem.setPermNonFrozen addr size Perm.rw)).setPhysMemAvail
          (s.physMemAvail - needed)).writeReg64 Reg.x0 0#64).advancePC

end Arm64



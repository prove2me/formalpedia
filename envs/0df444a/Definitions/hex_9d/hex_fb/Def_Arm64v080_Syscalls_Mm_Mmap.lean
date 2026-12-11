-- Prove2me | Definitions.hex_9d.hex_fb.Def_Arm64v080_Syscalls_Mm_Mmap
-- name    : Arm64v080_Syscalls_Mm_Mmap
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:10:36.713584+00:00
-- url     : https://prove2.me/theorems/9dfb00fa-ec9a-597e-8ef4-420e97ebe529
-- title:
--   Arm64.Trusted.Syscalls.Mm.Mmap (v0.80.0) — Linux Virtual Memory brk, mmap, & munmap Syscalls
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Mm/Mmap.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Mm/Mmap.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Mm/Mmap.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Mm/Mmap.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Mm/Mmap.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi

/-!
# Linux Virtual Memory `brk`, `mmap`, & `munmap` Syscalls (`Arm64.Trusted.Syscalls.Mm.Mmap`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `mm/mmap.c:115` (`SYSCALL_DEFINE1(brk, unsigned long, brk)` -> `check_brk_limits` -> `do_brk_flags` / `do_brk_munmap`)
  - `mm/mmap.c:1661` (`SYSCALL_DEFINE6(mmap_pgoff)` / `ksys_mmap_pgoff` -> `vm_mmap_pgoff` -> `do_mmap`)
  - `mm/vma.c:1718` (`do_vmi_munmap` / `vm_munmap`, invoked from `mm/mmap.c` `SYSCALL_DEFINE2(munmap)`)
  - `include/uapi/asm-generic/mman-common.h:10` (`PROT_NONE = 0x0`, `PROT_READ | PROT_WRITE = 0x3`, `MAP_PRIVATE | MAP_ANONYMOUS = 0x22`, `MAP_STACK = 0x20000`, `MAP_FIXED = 0x10`)
  - `include/linux/mman.h:158` (`calc_vm_flag_bits`: `MAP_STACK` maps to advisory `VM_NOHUGEPAGE`)
- **Purpose & Key Exports**: `Memory.unmapNonFrozen`,
  `Memory.setPermNonFrozen`, `PAGE_SIZE`, `USER_VA_LIMIT`, `pageAlignUp`, `MMAP_PROT_NONE`,
  `MMAP_PROT_RW`, `MMAP_FLAGS_PRIVATE_ANON`, `MMAP_FLAGS_PRIVATE_ANON_STACK`, `MAP_FIXED`,
  `MMAP_FLAGS_PRIVATE_ANON_FIXED`,
  `MMAP_MIN_ADDR`, `SYS_BRK` (`214`), `SYS_MUNMAP` (`215`), `SYS_MMAP` (`222`), `ValidMmapAddr`,
  `execMmapAt`, `execMmapRel`, `execMunmap`, `BRK_GUARD_GAP`, and `execBrk`.
-/

@[expose] public section

namespace Arm64

namespace Mem

/-- Unmap all non-frozen bytes of `[base, base + len)` (they lose their cell); frozen bytes
    (`some Perm.ro`, `some Perm.rx`) and bytes outside the range are unchanged. Used for `munmap`
    (`do_vmi_munmap` in `mm/vma.c:1718`), which unmaps both `Perm.rw` and `Perm.protNone` pages
    while leaving already-unmapped holes unmapped. Never touches frozen bytes. -/
def unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a => if (a - base).toNat < len && !(m.perm a).frozen then none else m.cells a⟩

/-- Set the permission of all non-frozen mapped bytes in `[base, base + len)` to `p`'s protection
    bits, preserving their byte values, `lazyFree` state, and `anon` state; frozen and unmapped
    bytes (and bytes outside the range) are unchanged. Used for `mprotect` transitions between
    `Perm.rw` and `Perm.protNone` (`mm/mprotect.c` `change_protection`, which updates PTE protection
    bits without clearing `folio_test_lazyfree` or changing VMA `vm_ops`). Never touches frozen bytes. -/
def setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
    else
      m.cells a⟩

end Mem

/-- Linux page size on AArch64 (4 KiB granule, `arch/arm64/include/asm/page-def.h:16`). -/
def PAGE_SIZE : Nat := 4096

/-- Round `n` up to a multiple of `PAGE_SIZE`. -/
def pageAlignUp (n : Nat) : Nat := (n + (PAGE_SIZE - 1)) / PAGE_SIZE * PAGE_SIZE

/-- `mmap` / `mprotect` `prot` argument `PROT_NONE` (`0x0`, `include/uapi/asm-generic/mman-common.h:13`). -/
def MMAP_PROT_NONE : BitVec 64 := 0x0#64

/-- `mmap` / `mprotect` `prot` argument `PROT_READ | PROT_WRITE` (`0x3`, `include/uapi/asm-generic/mman-common.h:10-11`). -/
def MMAP_PROT_RW : BitVec 64 := 0x3#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS` (`0x22`, `include/uapi/asm-generic/mman-common.h:20-23`). -/
def MMAP_FLAGS_PRIVATE_ANON : BitVec 64 := 0x22#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS | MAP_STACK`
    (`0x20022`, `include/uapi/asm-generic/mman-common.h:20-28`; `MAP_STACK = 0x20000` maps only to
    advisory `VM_NOHUGEPAGE` in `include/linux/mman.h:158-159`). -/
def MMAP_FLAGS_PRIVATE_ANON_STACK : BitVec 64 := 0x20022#64

/-- `mmap` `flags` bit `MAP_FIXED` (`0x10`, `include/uapi/asm-generic/mman-common.h:22`). -/
def MAP_FIXED : BitVec 64 := 0x10#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`
    (`0x32 = MMAP_FLAGS_PRIVATE_ANON ||| MAP_FIXED`). -/
def MMAP_FLAGS_PRIVATE_ANON_FIXED : BitVec 64 := 0x32#64

/-- Lowest address at which the model starts any `mmap` / `mremap` mapping (`65536`): the
    `MAP_FIXED` lower bound in `execMmapRel` and the floor of non-fixed placements accepted by
    `ValidMmapAddr`. Linux refuses lower
    addresses to processes without `CAP_SYS_RAWIO` (`cap_mmap_addr` in `security/commoncap.c`
    checks `dac_mmap_min_addr`, the `vm.mmap_min_addr` sysctl; `CONFIG_LSM_MMAP_MIN_ADDR` adds
    a second bound). `65536` is the value Debian, Ubuntu and Fedora set and the default
    `CONFIG_LSM_MMAP_MIN_ADDR`; the model assumes the effective bound is exactly this value
    (`MAP_FIXED` below it fails closed, and non-fixed placements never land below it). -/
def MMAP_MIN_ADDR : Nat := 65536

/-- Linux AArch64 `brk` syscall number (`__NR_brk = 214`, `include/uapi/asm-generic/unistd.h:593`, `mm/mmap.c:115`). -/
def SYS_BRK : BitVec 64 := 214#64

/-- Linux AArch64 `munmap` syscall number (`__NR_munmap = 215`, `include/uapi/asm-generic/unistd.h:595`, `mm/vma.c:1718`). -/
def SYS_MUNMAP : BitVec 64 := 215#64

/-- Linux AArch64 `mmap` syscall number (`__NR_mmap = 222`, `include/uapi/asm-generic/unistd.h:609`, `mm/mmap.c:1661`). -/
def SYS_MMAP : BitVec 64 := 222#64

/-- Valid page-aligned unmapped placement `[base, base + size)` for a non-fixed anonymous `mmap`
    or `mremap(..., MREMAP_MAYMOVE)` request of `size` bytes (`mm/mmap.c` `get_unmapped_area` ->
    `security_mmap_addr`): `size` is positive and `PAGE_SIZE`-aligned, `base` is `PAGE_SIZE`-aligned
    within `[MMAP_MIN_ADDR, USER_VA_LIMIT - size]`, and every byte in `[base, base + size)` is
    currently unmapped (`m.canMap base size = true`). -/
def ValidMmapAddr (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  0 < size ∧ size % PAGE_SIZE = 0 ∧
  MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
  base.toNat + size ≤ USER_VA_LIMIT ∧ m.canMap base size = true

/-- Post-state of an anonymous `mmap` placed at `base` for `size` bytes with protection
    `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}` over `baseMem` (default `s.mem`) with `reclaimed`
    previously-committed bytes (default `0`). -/
def execMmapAt (s : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory := s.mem) (reclaimed : Nat := 0) : State :=
  if prot == MMAP_PROT_NONE then
    let s1 := s.setMem ((baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone)
    let s2 := if reclaimed == 0 then s1 else s1.setPhysMemAvail (s.physMemAvail + reclaimed)
    (s2.writeReg64 Reg.x0 base).advancePC
  else if !decide (size ≤ s.physMemAvail + reclaimed) then
    s.setStatus .OutOfMemory
  else
    (((s.setMem (baseMem.mapZero base size)).setPhysMemAvail
      (s.physMemAvail + reclaimed - size)).writeReg64 Reg.x0 base).advancePC

/-- Relational anonymous private `mmap(addr, len, prot, flags, fd, 0)` (`__NR_mmap = 222`,
    `mm/mmap.c:1661` `ksys_mmap_pgoff` -> `do_mmap`) with
    `prot ∈ {PROT_NONE (0), PROT_READ | PROT_WRITE (3)}` and
    `flags ∈ {MAP_PRIVATE | MAP_ANONYMOUS (0x22), MAP_PRIVATE | MAP_ANONYMOUS | MAP_STACK (0x20022),
    MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED (0x32)}` (`MAP_STACK` is an advisory `VM_NOHUGEPAGE`
    no-op on Linux AArch64; `MAP_FIXED | MAP_STACK = 0x20032` remains fail-closed).
    Linux ignores `fd` for anonymous mappings, and so does the model. With `size := pageAlignUp len`
    and `newPerm := Perm.protNone` when `prot = 0`, `Perm.rw` when `prot = 3`:
    - `[INTENTIONAL_SCOPE]`: other `prot`/`flags`/offset combinations (file mappings, `MAP_SHARED`,
      `PROT_READ` alone, `PROT_EXEC`, a non-zero offset, ...) are unmodeled and raise `.Exception`
      rather than being silently approximated;
    - `len = 0` returns `-EINVAL`;
    - **without `MAP_FIXED`**, Linux treats `addr` as a hint only; `[INTENTIONAL_OVERAPPROX]`: the
      model non-deterministically selects any `base` satisfying `ValidMmapAddr s.mem base size`
      (`mm/mmap.c` `get_unmapped_area`), or transitions to `ExecStatus.OutOfMemory` when no free gap
      of `size` bytes exists in `[MMAP_MIN_ADDR, USER_VA_LIMIT)`;
    - **with `MAP_FIXED`** (used for `PROT_NONE` guard pages and `PROT_READ | PROT_WRITE`
      demand-zero page overlays), `addr` must be page-aligned within `[MMAP_MIN_ADDR, 2 ^ 48 - size]`
      (`mm/mmap.c` `get_unmapped_area` -> `security_mmap_addr`) and touch no frozen bytes. With
      `reclaimed := s.mem.countRw addr size`, `prot = PROT_NONE` replaces `[addr, addr + size)`
      with zero-filled `Perm.protNone` pages and refunds `reclaimed` to `s.physMemAvail`;
      `prot = PROT_READ | PROT_WRITE` transitions to `ExecStatus.OutOfMemory` when
      `size > s.physMemAvail + reclaimed`, and otherwise replaces `[addr, addr + size)` with
      zero-filled `Perm.rw` pages and sets `s.physMemAvail := s.physMemAvail + reclaimed - size`.
    - **Physical memory accounting (`s.physMemAvail`)**: `PROT_NONE` mappings consume `0` physical
      bytes (`accountable_mapping` in `mm/mmap.c`); `PROT_READ | PROT_WRITE` mappings deduct the net
      newly committed writable bytes (`size` for non-fixed mappings, `size - reclaimed` net for
      `MAP_FIXED`) from `s.physMemAvail`, transitioning to `ExecStatus.OutOfMemory` if insufficient. -/
def execMmapRel (s s' : State) : Prop :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s' = s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s' = s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s' = s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      s' = execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := pageAlignUp len
    (∃ base, ValidMmapAddr s.mem base size ∧ s' = execMmapAt s base size prot) ∨
    ((¬ ∃ base, ValidMmapAddr s.mem base size) ∧ s' = s.setStatus .OutOfMemory)

/-- `munmap(addr, len)` (`__NR_munmap = 215`, `mm/mmap.c:1093` `vm_munmap` -> `mm/vma.c:1718`
    `do_vmi_munmap`).
    Strips any AArch64 user TBI tag via `addr := untaggedAddr X0` (`mm/mmap.c:1093`), and with
    `size := pageAlignUp len`:
    - if `addr` is not page-aligned (`addr.toNat % PAGE_SIZE != 0`), `len == 0`, or
      `[addr, addr + size)` exceeds the 48-bit user virtual address space
      (`addr.toNat + size > 2 ^ 48`), returns `-EINVAL`;
    - `[INTENTIONAL_SCOPE]`: if `[addr, addr + size)` intersects any frozen byte (`some Perm.ro` or
      `some Perm.rx`), fails closed with `.Exception "munmap on frozen memory"`;
    - otherwise unmaps all non-frozen bytes in `[addr, addr + size)` (`s.mem.unmapNonFrozen addr size`,
      allowing already-unmapped holes in the range per POSIX/Linux), refunds
      `s.mem.countRw addr size` to `s.physMemAvail`, and returns `0`. -/
def execMunmap (s : State) : State :=
  let addr := untaggedAddr (s.readReg64 Reg.x0)
  let len := (s.readReg64 Reg.x1).toNat
  let size := pageAlignUp len
  if addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ 2 ^ 48) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if !s.mem.allPerm (fun p => !p.frozen) addr size then
    s.setStatus (.Exception "munmap on frozen memory")
  else
    let reclaimed := s.mem.countRw addr size
    (((s.setMem (s.mem.unmapNonFrozen addr size)).setPhysMemAvail
      (s.physMemAvail + reclaimed)).writeReg64 Reg.x0 0#64).advancePC

/-- `256`-page (`1 MiB = 1,048,576` B) virtual-address guard gap above `newPage` enforced by
    `execBrk` (`stack_guard_gap = 256UL << PAGE_SHIFT` in `mm/mmap.c:186` `vm_start_gap(next)`),
    subsuming both the 1-page `find_vma_intersection(mm, oldbrk, newbrk + PAGE_SIZE)` guard against
    ordinary VMAs and the 256-page `VM_GROWSDOWN` guard below the stack VMA. -/
def BRK_GUARD_GAP : Nat := 256 * PAGE_SIZE

/-- `brk(addr)` (`__NR_brk = 214`, `mm/mmap.c:115` `SYSCALL_DEFINE1(brk)` -> `do_brk_flags` /
    `do_brk_munmap`): query or adjust the program break deterministically.
    - `[INTENTIONAL_SCOPE]`: models single-threaded user-space execution under
      `RLIMIT_DATA = RLIM_INFINITY` and `RLIMIT_AS = RLIM_INFINITY` (`check_data_rlimit` in
      `mm/mmap.c:134`, `may_expand_vm` in `mm/vma.c:3028`), `mm->map_count ≤ sysctl_max_map_count`
      (`mm/vma.c:3031`), and no active `MCL_FUTURE` (`mlock_future_ok` in `mm/vma.c:3034`).
    - Query or below-base (`addr = 0` or `addr < s.brkStart`): returns the current break `s.brk`
      with memory and `s.brk` unchanged.
    - Shrink or same-page (`newPage ≤ oldPage`, where `oldPage := pageAlignUp s.brk.toNat` and
      `newPage := pageAlignUp addr.toNat`, `shrinkBytes := oldPage - newPage`):
      - if `newPage == oldPage` (`mm/mmap.c:145`), updates `s.brk := addr` and returns `addr`;
      - if `newPage < oldPage` and `[newPage, oldPage)` contains no mapped byte
        (`s.mem.canMap (BitVec.ofNat 64 newPage) shrinkBytes`, e.g. after `munmap` of the entire
        heap tail, matching `!brkvma || brkvma->vm_start >= oldbrk` in `mm/mmap.c:167`),
        returns the unchanged `s.brk` (`origbrk`) with memory and `physMemAvail` unchanged;
      - if `newPage < oldPage` and `[newPage, oldPage)` intersects any frozen byte, fails closed
        with `.Exception "brk shrink on frozen memory"`;
      - otherwise unmaps all non-frozen pages `[newPage, oldPage)` (`s.mem.unmapNonFrozen`,
        `do_brk_munmap` in `mm/mmap.c:155`), refunds `s.mem.countRw newPage shrinkBytes` to
        `s.physMemAvail`, sets `s.brk := addr`, and returns `addr`.
    - Grow (`oldPage < newPage`, `growBytes := newPage - oldPage`):
      1. **VMA collision + `BRK_GUARD_GAP` (`256 * PAGE_SIZE = 1 MiB`) guard gap**
         (`newbrk + PAGE_SIZE > vm_start_gap(next)` in `mm/mmap.c:186`): if
         `newPage + BRK_GUARD_GAP > USER_VA_LIMIT` or
         `!s.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP)`, returns the
         unchanged `s.brk` in `X0` with `status = .Running` so allocators
         deterministically fall back to `SYS_mmap`.
      2. **Physical memory budget**: if `s.physMemAvail < growBytes`, transitions to
         `ExecStatus.OutOfMemory`.
      3. Otherwise maps `[oldPage, newPage)` read-write and zero-filled (`s.mem.mapZero`), deducts
         `growBytes` from `s.physMemAvail`, sets `s.brk := addr`, and returns `addr`. -/
def execBrk (s : State) : State :=
  let addr := s.readReg64 Reg.x0
  if addr == 0#64 || addr.ult s.brkStart then
    (s.writeReg64 Reg.x0 s.brk).advancePC
  else
    let oldPage := pageAlignUp s.brk.toNat
    let newPage := pageAlignUp addr.toNat
    if newPage == oldPage then
      ((s.setBrk addr).writeReg64 Reg.x0 addr).advancePC
    else if newPage < oldPage then
      let shrinkBase := BitVec.ofNat 64 newPage
      let shrinkBytes := oldPage - newPage
      if s.mem.canMap shrinkBase shrinkBytes then
        (s.writeReg64 Reg.x0 s.brk).advancePC
      else if !s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes then
        s.setStatus (.Exception "brk shrink on frozen memory")
      else
        let reclaimed := s.mem.countRw shrinkBase shrinkBytes
        let mem := s.mem.unmapNonFrozen shrinkBase shrinkBytes
        ((((s.setBrk addr).setMem mem).setPhysMemAvail (s.physMemAvail + reclaimed)).writeReg64
          Reg.x0 addr).advancePC
    else
      let growBytes := newPage - oldPage
      if !decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT) ||
          !s.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) then
        (s.writeReg64 Reg.x0 s.brk).advancePC
      else if !decide (growBytes ≤ s.physMemAvail) then
        s.setStatus .OutOfMemory
      else
        let mem := s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes
        ((((s.setBrk addr).setMem mem).setPhysMemAvail (s.physMemAvail - growBytes)).writeReg64
          Reg.x0 addr).advancePC

end Arm64



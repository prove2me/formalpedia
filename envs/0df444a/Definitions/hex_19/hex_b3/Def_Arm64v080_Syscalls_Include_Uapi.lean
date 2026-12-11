-- Prove2me | Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
-- name    : Arm64v080_Syscalls_Include_Uapi
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:07:41.721477+00:00
-- url     : https://prove2.me/theorems/19b3d08a-7e80-5aaf-88ec-239939c55499
-- title:
--   Arm64.Trusted.Syscalls.Include.Uapi (v0.80.0) — Shared UAPI Helpers & Syscall Table Dispatcher
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Include/Uapi.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Include/Uapi.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Include/Uapi.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Include/Uapi.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Include/Uapi.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_53.hex_ad.Def_Arm64v080_Linux_Program
public import Definitions.hex_64.hex_20.Def_Arm64v080_Syscalls_Include_Errno
public import Definitions.hex_f2.hex_3e.Def_Arm64v080_Pure_Bytes

/-!
# Shared UAPI Helpers & Syscall Table Dispatcher (`Arm64.Trusted.Syscalls.Include.Uapi`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `arch/arm64/kernel/syscall.c:55` (`el0_svc_common`: reads `X8` syscall number, `X0..X5` args,
    writes return value to `X0`)
  - `include/uapi/asm-generic/unistd.h` (AArch64 generic syscall numbering)
- **Purpose & Key Exports**: Single-thread process/thread ID (`SIM_TID`), 48-bit user virtual
  address space ceiling (`USER_VA_LIMIT`), AArch64 top-byte-ignore pointer untagging (`untaggedAddr`),
  per-call transfer cap (`MAX_RW_COUNT`), little-endian byte encoders (`leBytes32`, `leBytes64`),
  and explicit `(nr, handler)` table dispatch (`Syscall.dispatch`).
-/

@[expose] public section

namespace Arm64

/-- Deterministic process and thread ID (`1`) returned by single-thread identity syscalls
    (`[INTENTIONAL_SCOPE]`: `kernel/sys.c:966` `sys_getpid`, `kernel/sys.c:979` `sys_gettid`). -/
def SIM_TID : BitVec 64 := 1#64

/-- Upper bound of the 48-bit Linux AArch64 user virtual address space
    (`TASK_SIZE_64 = 2 ^ 48` under `CONFIG_ARM64_VA_BITS=48` / `TCR_EL1.T0SZ = 16` with 4 KiB
    pages, `arch/arm64/include/asm/memory.h:100`, `include/asm-generic/access_ok.h:31`
    `__access_ok`; `[INTENTIONAL_SCOPE]`: assumes a `VA_BITS=48` kernel rather than 39/42/47-bit VA
    configurations where `access_ok` rejects addresses in `[2 ^ VA_BITS, 2 ^ 48)` with `-EFAULT`). -/
def USER_VA_LIMIT : Nat := 2 ^ 48

/-- Strip an AArch64 Top-Byte-Ignore (`TBI`) user-pointer tag per Linux `untagged_addr(addr)`
    (`arch/arm64/include/asm/memory.h:287-294`, `__addr &= sign_extend64(__addr, 55)`): clears
    bits `[63:56]` when bit `55` is `0` (user-half tagged pointers) and leaves `addr` unchanged
    when bit `55` is `1`. Applied unconditionally by Linux `munmap`, `mremap` (`old_address`),
    `mprotect`, and `madvise` regardless of `PR_TAGGED_ADDR_ENABLE`. -/
def untaggedAddr (addr : BitVec 64) : BitVec 64 :=
  if addr.getLsbD 55 then addr else addr &&& 0x00ffffffffffffff#64

/-- Largest byte count a single read or write transfers (`MAX_RW_COUNT = INT_MAX & PAGE_MASK =
    0x7ffff000`, `include/linux/fs.h:2447`). -/
def MAX_RW_COUNT : Nat := 0x7ffff000

namespace Syscall

/-- Relational Linux AArch64 supervisor-call handler (`SvcRel LinuxOsState LinuxVmMeta`). -/
abbrev SyscallRel := SvcRel LinuxOsState LinuxVmMeta

/-- Dispatch a Linux AArch64 supervisor call (`SVC #0`, `arch/arm64/kernel/syscall.c:55`
    `el0_svc_common`) on `X8` over an explicit `(nr, rel)` table.
    - `[INTENTIONAL_SCOPE]`: Any syscall number absent from `table` fails closed with
      `.Exception "unmodeled syscall (svc)"`. -/
def dispatch (table : List (BitVec 64 × SyscallRel)) (s s' : State) : Prop :=
  match table.find? (·.1 == s.readReg64 Reg.x8) with
  | some (_, h) => h s s'
  | none        => s' = s.setStatus (.Exception "unmodeled syscall (svc)")

end Syscall

/-- Look up 32-bit signed descriptor `rawFd` in `s.fs.fds`: returns `-EBADF` on negative or
    unallocated `fd ≥ 3`, fails closed on unallocated `fd < 3`, and invokes `k fd desc` otherwise. -/
abbrev withOpenFd (s : State) (rawFd : BitVec 32) (k : BitVec 64 → FdEntry → State) : State :=
  if rawFd.slt 0#32 then (s.writeReg64 Reg.x0 (-EBADF)).advancePC
  else
    let fd := rawFd.zeroExtend 64
    match s.fs.fds fd with
    | none =>
      if fd < 3#64 then s.setStatus (.Exception "unmodeled stdio fd")
      else (s.writeReg64 Reg.x0 (-EBADF)).advancePC
    | some desc => k fd desc

end Arm64



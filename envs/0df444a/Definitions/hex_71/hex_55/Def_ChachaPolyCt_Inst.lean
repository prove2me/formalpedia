-- Prove2me | Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
-- name    : ChachaPolyCt_Inst
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T10:32:38.615298+00:00
-- url     : https://prove2.me/theorems/7155ad8f-e72d-5be4-8744-bf2b5670ada4
-- title:
--   Vocabulary for the system calls of the constant-time ChaCha20-Poly1305 executable (argument agreement, register-only calls, normal returns)
-- statement:
--   Definitions shared by the lemmas about one `svc #0` (a Linux system call) made by the executable of the constant-time ChaCha20-Poly1305 mission. They extend bundle `ChachaPolyCt_Calls` and name no address of the executable.
--
--   - `ArgEq s₁ s₂`: the two states agree on the general registers `x0`–`x5` (the system-call arguments) and `x8` (the system-call number).
--   - `svcArgs s s' nr`: the argument list that the semantics' `svcObs` event records for a register-only system call `nr` made at `s` and returning at `s'`: for `brk` (214) `x0`; for `munmap` (215) `x0`, `x1`; for `mremap` (216) `x0`–`x4`; for `mmap` (222) `x0`–`x5`; for any other number `x0`–`x2`; in each case followed by the value of `x0` at `s'` (the result).
--   - `RegOnly nr`: `nr` is one of the register-only system calls the allocator makes: `brk` (214), `munmap` (215), `mremap` (216), `mmap` (222), `mprotect` (226), `madvise` (233).
--   - `KRet s s'`: `s'` is `s` with its memory and operating-system state replaced by some `m` and `o`, `x0` set to some value, and the program counter advanced by 4.
--   - `MremapRet s s'`: `s'` is `s` with its memory replaced by some `m`, its physical memory budget by some `n`, `x0` set to some value, and the program counter advanced by 4.
--   - `SvcRet s t`: as the caller sees a normal return: `t.pc = s.pc + 4`, and `t` has the status of `s`, every general register of `s` other than `x0`, and its stack pointer, flags (`PSTATE`), vector registers, `PSTATE.DIT`, thread pointer (`TPIDR_EL0`), `FPSR` and store-exclusive schedule.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), vocabulary for system calls of the executable (argument agreement, register-only calls, normal returns); ours

import Definitions.hex_80.hex_e8.Def_Arm64v080_Linux_State

/-!
# Vocabulary for the system calls of the mission's executable

Definitions that lemmas about one `svc #0` of the executable's allocator code share: the
argument registers two runs agree on (`ArgEq`), the arguments the constant-time projection keeps
for a register-only call (`svcArgs`, `RegOnly`), and the shapes of a normal return from the
kernel (`KRet`, `MremapRet`, `SvcRet`).
-/

namespace ChachaPolyCt.Inst

open Arm64

/-- The system-call argument registers `x0`–`x5` and the number register `x8` of two states
agree. -/
def ArgEq (s₁ s₂ : State) : Prop :=
  ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i

/-- The argument list of the `svcObs` event of a register-only system call `nr` made at `s` and
returning at `s'`: `brk` (214) `x0`; `munmap` (215) `x0`, `x1`; `mremap` (216) `x0`–`x4`; `mmap`
(222) `x0`–`x5`; any other number `x0`–`x2`; each followed by the returned `x0` of `s'`. -/
def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

/-- The register-only system calls the allocator makes: `brk` (214), `munmap` (215), `mremap`
(216), `mmap` (222), `mprotect` (226), `madvise` (233). -/
def RegOnly (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 226#64 ∨ nr = 233#64

/-- `s'` is a normal return of a system call made at `s`: some memory `m` and operating-system
state `o` replace those of `s`, `x0` is set to some `x`, and the program counter advances by 4. -/
def KRet (s s' : State) : Prop :=
  ∃ (m : Memory) (o : LinuxOsState) (x : BitVec 64),
    s' = (({ s with mem := m, os := o } : State).writeReg64 Reg.x0 x).advancePC

/-- `s'` is a normal return of `mremap` made at `s`: some memory `m` and physical memory budget
`n` replace those of `s`, `x0` is set to some `x`, and the program counter advances by 4. -/
def MremapRet (s s' : State) : Prop :=
  ∃ (m : Memory) (n : Nat) (x : BitVec 64),
    s' = (((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC

/-- `t` is a normal return of a system call at `s`, as the caller sees it: the program counter
advanced by 4, the status kept, every general register other than `x0` kept, and the stack
pointer, flags, vector registers, `PSTATE.DIT`, thread pointer, `FPSR` and the store-exclusive
schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

end ChachaPolyCt.Inst



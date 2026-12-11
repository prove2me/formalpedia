-- Prove2me | Definitions.hex_65.hex_b7.Def_Arm64v080_ISA_State
-- name    : Arm64v080_ISA_State
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:04:52.788041+00:00
-- url     : https://prove2.me/theorems/65b7796c-9fa3-54ae-a69a-d192799b7db5
-- title:
--   Arm64.Trusted.ISA.State (v0.80.0) — ARM64 Architectural Machine State
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/ISA/State.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA/State.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/ISA/State.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA/State.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/ISA/State.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_57.hex_fe.Def_Arm64v080_ISA_Syntax
public import Definitions.hex_42.hex_17.Def_Arm64v080_ISA_Memory

/-!
# ARM64 Architectural Machine State (`Arm64.CpuState`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Pure architectural AArch64 CPU state (`CpuState OsExt VmExt`,
  defaulting to `OsExt := Unit`, `VmExt := Unit`), register files (`RegFile`, `VRegFile`),
  condition flags (`PState`), `FPSR` exception/saturation masks (`fpsr*`), execution status
  (`ExecStatus`), and architectural accessors/mutators (`readReg64`/`writeReg64`, `readReg32`/
  `writeReg32`, `readReg`/`writeReg`, `readVReg*`/`writeVReg*`, `advancePC`, `setPC`, `setPState`,
  `setFpsr`, `orFpsr`, `setDit`, `setMem`, `setStatus`, `exclWillFail`, `stepExclOracle`,
  `spAligned`).
- **OS Extension**: Operating-system-specific state (such as Linux `FsState`, signal
  dispositions, `brk`, `trace`, and `physMemAvail`) lives outside `Arm64.Trusted.ISA` in an
  OS-extension record supplied as `OsExt` (for Linux, see `Arm64/Trusted/Linux/State.lean`).
-/

@[expose] public section

namespace Arm64

/-- Processor condition flags (`N`, `Z`, `C`, `V`). -/
@[ext]
structure PState where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace PState

/-- All condition flags clear (`NZCV = 0b0000`). -/
def zero : PState := { n := false, z := false, c := false, v := false }

/-- Construct `PState` from a 4-bit `nzcv` immediate (`N=bit 3, Z=bit 2, C=bit 1, V=bit 0`). -/
def ofBits4 (b : BitVec 4) : PState :=
  { n := b.getLsbD 3
    z := b.getLsbD 2
    c := b.getLsbD 1
    v := b.getLsbD 0 }

end PState

/-- General-purpose register file (`X0..X30`, indexed by `BitVec 5`). -/
@[ext]
structure RegFile where
  regs : BitVec 5 → BitVec 64

namespace RegFile

/-- The default `RegFile` holds zero in every register. -/
instance : Inhabited RegFile := ⟨{ regs := fun _ => 0#64 }⟩

/-- The all-zero general-purpose register file. -/
def empty : RegFile := { regs := fun _ => 0#64 }

/-- Read general-purpose register `idx`. Note this is the raw indexed read; `XZR`/`SP`
    disambiguation happens in `CpuState.readReg64`. -/
def read (rf : RegFile) (idx : BitVec 5) : BitVec 64 :=
  rf.regs idx

/-- Write general-purpose register `idx`. Note this is the raw indexed write; `XZR`/`SP`
    disambiguation happens in `CpuState.writeReg64`. -/
def write (rf : RegFile) (idx : BitVec 5) (val : BitVec 64) : RegFile :=
  { regs := fun i => if i = idx then val else rf.regs i }

end RegFile

/-- 128-bit SIMD/FP register file (`V0..V31` / `Q0..Q31` / `D0..D31` / `S0..S31` / `H0..H31` / `B0..B31`, indexed by `BitVec 5`). -/
@[ext]
structure VRegFile where
  regs : BitVec 5 → BitVec 128

namespace VRegFile

/-- The default `VRegFile` holds zero in every SIMD/FP register. -/
instance : Inhabited VRegFile := ⟨{ regs := fun _ => 0#128 }⟩

/-- The all-zero SIMD/FP register file. -/
def empty : VRegFile := { regs := fun _ => 0#128 }

/-- Read the full 128 bits of SIMD/FP register `idx`. -/
def read (vf : VRegFile) (idx : BitVec 5) : BitVec 128 :=
  vf.regs idx

/-- Write the full 128 bits of SIMD/FP register `idx`. -/
def write (vf : VRegFile) (idx : BitVec 5) (val : BitVec 128) : VRegFile :=
  { regs := fun i => if i = idx then val else vf.regs i }

end VRegFile

/-- Execution status of the machine state. -/
inductive ExecStatus where
  | Running
  | Halted
  | Exited (code : BitVec 64)
  /-- Fatal signal termination (for example delivering `SIGABRT = 6` to the calling thread). -/
  | Signaled (sig : BitVec 7)
  /-- A panic entry point was reached (with `panic = abort`, never returns). -/
  | Panicked
  /-- A virtual-memory or physical-memory exhaustion condition occurred. -/
  | OutOfMemory
  | Exception (msg : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Modeled `FPSR` mask (`0x0800009f`): cumulative IEEE 754 exception flags
    `IOC` (bit 0), `DZC` (bit 1), `OFC` (bit 2), `UFC` (bit 3), `IXC` (bit 4),
    `IDC` (bit 7), and cumulative SIMD saturation flag `QC` (bit 27).
    All other bits (`[6:5]`, `[26:8]`, and AArch32-only `NZCV` `[31:28]`) are `RES0`. -/
def fpsrMask : BitVec 32 := 0x0800009f#32

/-- `FPSR.IOC` (bit 0): Invalid Operation cumulative exception flag. -/
def fpsrIOC : BitVec 32 := 0x00000001#32

/-- `FPSR.DZC` (bit 1): Divide by Zero cumulative exception flag. -/
def fpsrDZC : BitVec 32 := 0x00000002#32

/-- `FPSR.OFC` (bit 2): Overflow cumulative exception flag. -/
def fpsrOFC : BitVec 32 := 0x00000004#32

/-- `FPSR.UFC` (bit 3): Underflow cumulative exception flag. -/
def fpsrUFC : BitVec 32 := 0x00000008#32

/-- `FPSR.IXC` (bit 4): Inexact cumulative exception flag. -/
def fpsrIXC : BitVec 32 := 0x00000010#32

/-- `FPSR.IDC` (bit 7): Input Denormal cumulative exception flag. -/
def fpsrIDC : BitVec 32 := 0x00000080#32

/-- `FPSR.QC` (bit 27): Cumulative SIMD saturation flag. -/
def fpsrQC : BitVec 32 := 0x08000000#32

/-- Architectural AArch64 CPU state parameterized by an OS-specific extension record
    `OsExt` (defaulting to `Unit`) and per-byte virtual-memory metadata `VmExt` (defaulting to
    `Unit`).

    All fields except `os` are strictly architectural AArch64 user-space state:
    general-purpose registers (`regs`), SIMD/FP registers (`vregs`), `sp`, `pc`, `pstate`,
    `fpsr`, `tpidrEl0`, `dit`, finite LL/SC spurious-failure schedule (`exclFails`), byte-granular
    memory (`mem`), and execution status (`status`). -/
@[ext]
structure CpuState (OsExt : Type := Unit) (VmExt : Type := Unit) where
  regs      : RegFile := RegFile.empty
  vregs     : VRegFile := VRegFile.empty
  sp        : BitVec 64 := 0#64
  pc        : BitVec 64 := 0#64
  pstate    : PState := PState.zero
  mem       : Mem VmExt := Mem.empty
  tpidrEl0  : BitVec 64 := 0#64
  /-- Floating-point status register (`FPSR`), storing sticky IEEE 754 exception flags
      (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`, `IDC`) and cumulative SIMD saturation (`QC`). -/
  fpsr      : BitVec 32 := 0#32
  /-- Data Independent Timing control bit (`PSTATE.DIT`, `FEAT_DIT`), accessed via
      `MRS <Xt>, DIT` / `MSR DIT, <Xt>` (`bit 24` of `S3_3_C4_C2_5`) and `MSR DIT, #<imm4>`
      (`bit 0` of `CRm`). Reset to `false` on AArch64 reset (`PSR_MODE_EL0t`). -/
  dit       : Bool := false
  /-- Remaining schedule of spurious store-exclusive (`STXR*`/`STLXR*`/`STXP`/`STLXP`) failures.
      Every execution has finitely many spurious failures, adversarially placed: each
      non-faulting store-exclusive consumes the head (`headD false`), failing (`Ws := 1`,
      memory unchanged) on `true` and succeeding (`Ws := 0`, performing the store) on `false`
      or once `exclFails` is empty. -/
  exclFails : List Bool := []
  status    : ExecStatus := .Running
  /-- Operating-system-specific state extension (`Unit` for pure architectural ISA runs). -/
  os        : OsExt

instance {OsExt VmExt : Type} [Inhabited OsExt] : Inhabited (CpuState OsExt VmExt) :=
  ⟨{ os := default }⟩

namespace CpuState

/-- Read a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`). -/
def readVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 128 :=
  s.vregs.read idx

/-- Write a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`). -/
def writeVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 128) :
    CpuState OsExt VmExt :=
  { s with vregs := s.vregs.write idx val }

/-- Read the low 64 bits (`D0..D31`) of SIMD/FP register `idx`. -/
def readVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 64 :=
  (s.readVReg128 idx).truncate 64

/-- Write a 64-bit value (`D0..D31` or 64-bit vector `v.8b`/`v.4h`/`v.2s`/`v.1d`), zero-extending to 128 bits per AArch64 architecture. -/
def writeVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  s.writeVReg128 idx (val.zeroExtend 128)

/-- Read the low 32 bits (`S0..S31`) of SIMD/FP register `idx`. -/
def readVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) : BitVec 32 :=
  (s.readVReg128 idx).truncate 32

/-- Write a 32-bit value (`S0..S31`), zero-extending to 128 bits per AArch64 architecture. -/
def writeVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (idx : BitVec 5) (val : BitVec 32) :
    CpuState OsExt VmExt :=
  s.writeVReg128 idx (val.zeroExtend 128)

/-- Read a 64-bit register (`X0..X30`, `SP`, or `XZR`). -/
def readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) : BitVec 64 :=
  match r with
  | .gpr idx => if idx == 31#5 then 0#64 else s.regs.read idx
  | .sp      => s.sp
  | .xzr     => 0#64

/-- Write a 64-bit register (`X0..X30`, `SP`, or `XZR`). Writes to `XZR` are ignored. -/
def writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  { s with
    regs := match r with
      | .gpr idx => if idx == 31#5 then s.regs else s.regs.write idx val
      | _ => s.regs
    sp := match r with
      | .sp => val
      | _ => s.sp }

/-- Read the low 32 bits of a register (`W0..W30`, `WSP`, or `WZR`). -/
def readReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) : BitVec 32 :=
  (s.readReg64 r).truncate 32

/-- Write a 32-bit value to a register (`W0..W30`, `WSP`, or `WZR`), zero-extending to 64 bits per AArch64 architecture. -/
def writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (val : BitVec 32) :
    CpuState OsExt VmExt :=
  s.writeReg64 r (val.zeroExtend 64)

/-- Read register at width `w` (`W32` zero-extended to 64 bits, or `W64`). -/
def readReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) : BitVec 64 :=
  match w with
  | .W32 => (s.readReg32 r).zeroExtend 64
  | .W64 => s.readReg64 r

/-- Write register at width `w` (`W32` truncates to 32 bits and zero-extends to 64 bits; `W64` writes all 64 bits). -/
def writeReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : Width) (r : Reg) (val : BitVec 64) :
    CpuState OsExt VmExt :=
  s.writeReg64 r (match w with | .W32 => (val.truncate 32).zeroExtend 64 | .W64 => val)

/-- Advance `PC` by 4 bytes (`s.pc + 4`). -/
def advancePC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with pc := s.pc + 4#64 }

/-- Set `PC` to `newPC`. -/
def setPC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (newPC : BitVec 64) : CpuState OsExt VmExt :=
  { s with pc := newPC }

/-- Update `PState` flags. -/
def setPState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : CpuState OsExt VmExt :=
  { s with pstate := ps }

/-- Set `FPSR` to `fpsr`. -/
def setFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (fpsr : BitVec 32) : CpuState OsExt VmExt :=
  { s with fpsr := fpsr }

/-- Accumulate exception or saturation flags into `FPSR` (`s.fpsr ||| flags`). -/
def orFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (flags : BitVec 32) : CpuState OsExt VmExt :=
  { s with fpsr := s.fpsr ||| flags }

/-- Set `PSTATE.DIT` (`dit`). -/
def setDit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (dit : Bool) : CpuState OsExt VmExt :=
  { s with dit := dit }

/-- Update memory. -/
def setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : CpuState OsExt VmExt :=
  { s with mem := m }

/-- Update execution status. -/
def setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : ExecStatus) : CpuState OsExt VmExt :=
  { s with status := st }

/-- Update the OS extension record. -/
def setOs {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (os : OsExt) : CpuState OsExt VmExt :=
  { s with os := os }

/-- Whether the next non-faulting store-exclusive (`STXR*`/`STLXR*`/`STXP`/`STLXP`) will
    spuriously fail (`s.exclFails.headD false`). Once the finite list `s.exclFails` is
    exhausted, store-exclusives succeed (`false`). -/
def exclWillFail {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Bool :=
  s.exclFails.headD false

/-- Consume one store-exclusive failure decision (`s.exclFails.tail`). -/
def stepExclOracle {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { s with exclFails := s.exclFails.tail }

/-- Architectural stack pointer alignment predicate (`CheckSPAlignment()` in ARMv8-A pseudocode):
    whenever `SP` is used as the base register of a memory access, `SP` must be 16-byte aligned
    (`SP[3:0] == 0b0000`).

    Structured ASL: `arm-asl-extract query CheckSPAlignment` (`shared_pseudocode.xml`, see
    `.agents/skills/review-arm64-asl/SKILL.md`).

    See the ARM Architecture Reference Manual (DDI 0487):
    - [Section D1.4.10: Program Counter and stack pointer alignment](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-D-The-AArch64-System-Level-Architecture/%2DChapter-D1-The-AArch64-System-Level-Programmers--Model/%2DD1-4-Exceptions/%2DD1-4-10-Program-Counter-and-stack-pointer-alignment)
    - [Section C6.1.3: Use of the stack pointer](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-C-The-AArch64-Instruction-Set/%2DChapter-C6-A64-Base-Instruction-Descriptions/%2DC6-1-About-the-A64-base-instructions/%2DC6-1-3-Use-of-the-stack-pointer)
    - [Section J1.2.305: `CheckSPAlignment` pseudocode](https://developer.arm.com/documentation/ddi0487/latest/%2DPart-J-Architectural-Pseudocode/%2DChapter-J1-A-profile-Architecture-Pseudocode/%2DJ1-2-Pseudocode-for-AArch64-operation/%2DJ1-2-305-CheckSPAlignment) -/
@[inline] def spAligned {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Bool :=
  (s.sp &&& 0b1111#64) == 0#64

end CpuState

end Arm64



-- Prove2me | Definitions.hex_34.hex_c5.Def_Arm64V2_Cpu
-- name    : Arm64V2_Cpu
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:13:46.433899+00:00
-- url     : https://prove2.me/theorems/34c50680-d319-52bf-b80f-0c9c0418a923
-- title:
--   Arm64 semantics v2 — Arm64.V2.Cpu: the CPU as Linux reports it to a user process
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_Cpu.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_Cpu.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_Cpu.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_81.hex_79.Def_Arm64

/-!
# `Arm64.V2.Cpu`: the CPU as Linux reports it to a user process

v1 (`Arm64.Step`) executes every instruction it decodes, i.e. it models a CPU with every feature.
v2 takes the CPU as a parameter. A CPU is described by what Linux tells a process about it:

- `hwcap`, `hwcap2`: the `AT_HWCAP` / `AT_HWCAP2` auxiliary-vector words. Bit numbers are those
  of Linux 6.12 (Debian trixie), `arch/arm64/include/uapi/asm/hwcap.h`.
- `midr`: the value an EL0 `MRS Xt, MIDR_EL1` returns. Linux traps that read and emulates it
  (`emulate_mrs`, advertised by `HWCAP_CPUID`).

An instruction that needs a feature whose bit is clear is UNDEFINED in v2, and the process gets
`SIGILL` (`Arm64.V2.sigill`).

**Soundness direction.** Linux reports a feature bit only when every CPU the process can run on
has the feature (the system-wide sanitised ID registers). So a reported bit means the instructions
execute. A clear bit can be over-cautious: on a mixed system, or when the kernel hides a feature,
the hardware may still execute the instruction. v2 then faults where the real machine may not.
A proof that a run returns normally therefore never relies on such an instruction, and the real
run is the same. The model may fault more than the machine, never less.
-/

@[expose] public section

namespace Arm64.V2

/-- Which auxiliary-vector word a capability bit is in. -/
inductive HwcapWord where
  | hwcap
  | hwcap2
  deriving DecidableEq, Repr

/-- One Linux capability bit: word and bit number. -/
structure HwcapBit where
  word : HwcapWord
  bit : Fin 64
  deriving DecidableEq, Repr

/-- The CPU as a user process sees it. -/
structure Cpu where
  /-- `AT_HWCAP`. -/
  hwcap : BitVec 64
  /-- `AT_HWCAP2`. -/
  hwcap2 : BitVec 64
  /-- `MIDR_EL1` as read by an emulated EL0 `MRS`. -/
  midr : BitVec 64

/-- `cpu` reports capability bit `b`. -/
def Cpu.has (cpu : Cpu) (b : HwcapBit) : Bool :=
  match b.word with
  | .hwcap => cpu.hwcap.getLsbD b.bit.val
  | .hwcap2 => cpu.hwcap2.getLsbD b.bit.val

/-- `cpu` reports every bit in `bs`. -/
def Cpu.hasAll (cpu : Cpu) (bs : List HwcapBit) : Bool :=
  bs.all cpu.has

/-- A CPU reporting every capability bit, with `MIDR_EL1 = midr`. On it, v2 executes everything v1
executes. -/
def Cpu.full (midr : BitVec 64 := 0#64) : Cpu :=
  { hwcap := BitVec.allOnes 64, hwcap2 := BitVec.allOnes 64, midr }

namespace Hwcap

/-! Linux 6.12 `HWCAP_*` bits used by the instruction tables. Names follow the kernel's. -/

def FP : HwcapBit := ⟨.hwcap, 0⟩
def ASIMD : HwcapBit := ⟨.hwcap, 1⟩
def AES : HwcapBit := ⟨.hwcap, 3⟩
def PMULL : HwcapBit := ⟨.hwcap, 4⟩
def SHA1 : HwcapBit := ⟨.hwcap, 5⟩
def SHA2 : HwcapBit := ⟨.hwcap, 6⟩
def CRC32 : HwcapBit := ⟨.hwcap, 7⟩
/-- LSE atomics (`CAS`, `CASP`, `LDADD`, `SWP`, ...). -/
def ATOMICS : HwcapBit := ⟨.hwcap, 8⟩
/-- Half-precision scalar floating point (FEAT_FP16). -/
def FPHP : HwcapBit := ⟨.hwcap, 9⟩
/-- Half-precision Advanced SIMD (FEAT_FP16). -/
def ASIMDHP : HwcapBit := ⟨.hwcap, 10⟩
/-- EL0 reads of the ID registers and `MIDR_EL1` are emulated by the kernel. -/
def CPUID : HwcapBit := ⟨.hwcap, 11⟩
/-- `SQRDMLAH`/`SQRDMLSH` (FEAT_RDM). -/
def ASIMDRDM : HwcapBit := ⟨.hwcap, 12⟩
def JSCVT : HwcapBit := ⟨.hwcap, 13⟩
def FCMA : HwcapBit := ⟨.hwcap, 14⟩
/-- `LDAPR` (FEAT_LRCPC). -/
def LRCPC : HwcapBit := ⟨.hwcap, 15⟩
def DCPOP : HwcapBit := ⟨.hwcap, 16⟩
/-- `EOR3`, `BCAX`, `RAX1`, `XAR` (FEAT_SHA3). -/
def SHA3 : HwcapBit := ⟨.hwcap, 17⟩
def SM3 : HwcapBit := ⟨.hwcap, 18⟩
def SM4 : HwcapBit := ⟨.hwcap, 19⟩
/-- `SDOT`/`UDOT` (FEAT_DotProd). -/
def ASIMDDP : HwcapBit := ⟨.hwcap, 20⟩
def SHA512 : HwcapBit := ⟨.hwcap, 21⟩
def SVE : HwcapBit := ⟨.hwcap, 22⟩
/-- `FMLAL`/`FMLSL` (FEAT_FHM). -/
def ASIMDFHM : HwcapBit := ⟨.hwcap, 23⟩
def DIT : HwcapBit := ⟨.hwcap, 24⟩
/-- `LDAPUR`/`STLUR` (FEAT_LRCPC2). -/
def ILRCPC : HwcapBit := ⟨.hwcap, 26⟩
def FLAGM : HwcapBit := ⟨.hwcap, 27⟩
def SSBS : HwcapBit := ⟨.hwcap, 28⟩
def SB : HwcapBit := ⟨.hwcap, 29⟩
/-- FEAT_FPRCVT: `FCVT*`/`SCVTF`/`UCVTF` between SIMD&FP registers of different sizes. Defined
after Linux 6.12, which therefore always reports it clear. -/
def FPRCVT : HwcapBit := ⟨.hwcap, 34⟩
def DCPODP : HwcapBit := ⟨.hwcap2, 0⟩
def SVE2 : HwcapBit := ⟨.hwcap2, 1⟩
def FLAGM2 : HwcapBit := ⟨.hwcap2, 7⟩
def FRINT : HwcapBit := ⟨.hwcap2, 8⟩
def I8MM : HwcapBit := ⟨.hwcap2, 13⟩
def BF16 : HwcapBit := ⟨.hwcap2, 14⟩
def RNG : HwcapBit := ⟨.hwcap2, 16⟩
def MTE : HwcapBit := ⟨.hwcap2, 18⟩
def SME : HwcapBit := ⟨.hwcap2, 23⟩
def CSSC : HwcapBit := ⟨.hwcap2, 34⟩
def MOPS : HwcapBit := ⟨.hwcap2, 43⟩
def HBC : HwcapBit := ⟨.hwcap2, 44⟩
/-- FEAT_FAMINMAX: `FAMAX`, `FAMIN`. -/
def FAMINMAX : HwcapBit := ⟨.hwcap2, 50⟩
/-- FEAT_FP8 conversions (`F1CVTL`, ...). Also gates `FSCALE` (FEAT_FP8). -/
def F8CVT : HwcapBit := ⟨.hwcap2, 51⟩

end Hwcap

/-- The `SIGILL` a user process gets for an UNDEFINED instruction. The model delivers no signals
(as in v1, where faults end the run fail-closed with `.Exception`). -/
def sigill (s : State) : State :=
  { s with status := .Exception "SIGILL: instruction not implemented by this CPU" }

end Arm64.V2



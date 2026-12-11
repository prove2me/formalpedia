-- Prove2me | Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve
-- name    : AeadNoLeaksBoringssl_KopenCarve
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-11T03:09:20.330844+00:00
-- url     : https://prove2.me/theorems/dd7cced6-2e27-5ca4-86a2-59f8ed57bb96
-- title:
--   Definitions for the proof of chacha20_poly1305_open (no leaks)
-- statement:
--   The definitions the pieces of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open` share: the separation-logic and stepping lemmas, the segment programs, and the invariants at the labels of BoringSSL's AArch64 open kernel (`crypto/cipher/asm/chacha20_poly1305_armv8.pl`). They are those of the ChaCha20-Poly1305 mission's proof of the same function, under this mission's environment condition `EnvOk`, with `Reach` also requiring that the execution trace is unchanged (lemma `AeadNoLeaksK10Tr.trace_exec`: no instruction but `svc` writes it).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_open

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439

section
set_option autoImplicit false


namespace AeadNoLeaksK10Tr

open Arm64

theorem tr_writeReg64 (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).trace = s.trace := by
  unfold State.writeReg64; repeat' (first | rfl | split)
theorem tr_writeVReg128 (s : State) (r : VReg) (v : BitVec 128) : (s.writeVReg128 r v).trace = s.trace := by
  unfold State.writeVReg128; repeat' (first | rfl | split)

theorem tr_advancePC (s : State) : s.advancePC.trace = s.trace := rfl
theorem tr_setStatus (s : State) (x : ExecStatus) : (s.setStatus x).trace = s.trace := rfl
theorem tr_orFpsr (s : State) (f : BitVec 32) : (s.orFpsr f).trace = s.trace := rfl
theorem tr_applySimd (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).trace = s.trace := by
  unfold applySimdResult
  split
  · rw [tr_advancePC, tr_writeVReg128]
  · rfl

theorem tr_applySimdSat (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    (applySimdSatResult s rd r f).trace = s.trace := by
  unfold applySimdSatResult
  split
  · rw [tr_advancePC, tr_writeVReg128]
  · rw [tr_advancePC, tr_orFpsr, tr_writeVReg128]
  · rfl

theorem tr_simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), (simdLoadRegs sz m k vt ea s).trace = s.trace
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by
    rw [simdLoadRegs, tr_simdLoadRegs sz m k, tr_writeVReg128]

set_option maxHeartbeats 4000000 in
/-- No instruction but `svc` writes the execution trace. -/
theorem trace_exec (svc : State → State) (i : Instr) (s : State) (hi : ∀ n, i ≠ Instr.system false n) :
    (execInstWithSvc svc i s).trace = s.trace := by
  cases i <;> simp only [execInstWithSvc]
  all_goals (try dsimp only [execLdr, execLdrLit, execStr, execLdp, execStp, simdStoreRegs,
    execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execLogicalImm, execLogicalShift, execMoveWide,
    execBitfield, execCondSelect, execCondCompare, execDataProc1, execDataProc2, execDataProc3,
    State.writeReg64, State.writeReg32, State.writeReg, State.writeVReg128, State.writeVReg64, State.writeVReg32,
    State.advancePC, State.setPC, State.setPState, State.setFpsr, State.orFpsr, State.setMem, State.setStatus,
    State.nextOracle, State.stepExclOracle])
  all_goals
    repeat' first
      | rfl
      | exact tr_simdLoadRegs _ _ _ _ _ _
      | exact tr_applySimd _ _ _
      | exact tr_applySimdSat _ _ _ _
      | simp only [apply_ite State.trace, ite_self]
      | split
      | dsimp only
      | simp only [tr_advancePC, tr_setStatus, tr_writeVReg128, tr_writeReg64, tr_orFpsr]
  all_goals
    rename_i h _
    exact (hi _ (by rw [Bool.eq_false_iff.mpr h])).elim

end AeadNoLeaksK10Tr
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.SepCore
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

end Heap


end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
noncomputable def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

end Heap

/-! ## Memory facts about `write8` -/

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
noncomputable def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
noncomputable def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
noncomputable def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
noncomputable def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw


open Arm64

noncomputable def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

noncomputable def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
noncomputable def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
noncomputable def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ (∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) ∧
    ∀ n, i ≠ Instr.system false n

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt)
    (hv : ∀ n, i ≠ Instr.system false n := by
      intro n h
      first
        | (cases h; done)
        | (subst h; simp_all [noMidr])) :
    Gate cpu i := by
  refine ⟨?_, hm, hv⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

noncomputable def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ sf.trace = s.trace ∧ Q sf

/-! ## Loops -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

noncomputable abbrev T : CodeBlock := bsslAeadText

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
noncomputable def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

/-! ## Function addresses -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Call
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
noncomputable def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
noncomputable def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
noncomputable def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
noncomputable def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
noncomputable def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

/-! ## Hooks -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.PolyMath
/-! # The Poly1305 block multiplication of `chacha20_poly1305_armv8.pl`, as arithmetic

The macro `poly_mul` (26 instructions, registers `x8`–`x14`, `r = x16 + 2^64 x17`) multiplies the
accumulator `h = x8 + 2^64 x9 + 2^128 x10` by `r` and partially reduces modulo `2^130 - 5`.
`polyMulOut h0 h1 h2 r0 r1` is the triple it leaves in `x8, x9, x10`, written instruction by
instruction with the semantics' own `AddWithCarry64`; `polyMulOut_spec` says that its value is
`h * r - (2^130 - 5) * H` for some `H` and its top limb is at most `4`, when `h2 ≤ 7` and
`r0, r1 < 2^60` (a clamped `r`). -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

open Arm64

/-- `UMULH`. -/
noncomputable def umulh (x y : BitVec 64) : BitVec 64 := ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64

/-- `EXTR xd, xn, xm, #k` (64-bit): `((xn : xm) >> k)` truncated. -/
noncomputable def extr64 (n m : BitVec 64) (k : Nat) : BitVec 64 := ((n ++ m) >>> (k % 64)).truncate 64

/-- Sum and carry of `ADDS`/`ADCS`/`ADC`. -/
noncomputable def awc (x y : BitVec 64) (c : Bool) : BitVec 64 × Bool :=
  ((AddWithCarry64 x y c).1, (AddWithCarry64 x y c).2.c)

/-- The registers `(x8, x9, x10, x11, x12, x13, x14)` after `poly_mul`, from `h = (h0, h1, h2)`,
`r = (r0, r1)`. -/
noncomputable def polyMulRegs (h0 h1 h2 r0 r1 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let x11 := h0 * r0
  let x12 := umulh h0 r0
  let x13 := h1 * r0
  let x14 := umulh h1 r0
  let a1 := awc x12 x13 false
  let x12 := a1.1
  let x13 := h2 * r0
  let x13 := (awc x13 x14 a1.2).1
  let x14 := h0 * r1
  let x8 := umulh h0 r1
  let a2 := awc x12 x14 false
  let x12 := a2.1
  let x14 := h1 * r1
  let x9 := umulh h1 r1
  let a3 := awc x14 x8 a2.2
  let x14 := a3.1
  let x10 := h2 * r1
  let x10 := (awc x10 x9 a3.2).1
  let a4 := awc x13 x14 false
  let x13 := a4.1
  let x14 := (awc x10 0#64 a4.2).1
  let x10 := x13 &&& 3#64
  let x8 := x13 &&& 0xfffffffffffffffc#64
  let x13 := extr64 x14 x13 2
  let a5 := awc x8 x11 false
  let x8 := a5.1
  let x11 := x14 >>> 2
  let x9 := (awc x14 x11 a5.2).1
  let a6 := awc x8 x13 false
  let x8 := a6.1
  let a7 := awc x9 x12 a6.2
  let x9 := a7.1
  let x10 := (awc x10 0#64 a7.2).1
  (x8, x9, x10, x11, x12, x13, x14)

/-! ## Nat facts of the operations -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Port.Base
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Port

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksK10Fw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
noncomputable def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

noncomputable def Reach (cpu : Arm64.V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (Q : State → Prop)
    (s : State) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu (P pl ex) s sf ∧ sf.trace = s.trace ∧ Q sf

end AeadNoLeaksK10Port
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Port.Steps
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Port

open Arm64 Arm64.Obj
open AeadNoLeaksK10Fw (P )

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

end AeadNoLeaksK10Port
end

section
-- module Solutions.ChachaPoly2KopenC.Fw.PolyStep
/-! # `poly_mul` as one step of a run

The 26 instructions of the `poly_mul` macro of `chacha20_poly1305_armv8.pl` (`polyMulWords`;
`mul`/`umulh`/`adds`/`adcs`/`adc`/`and`/`extr`/`lsr` on `x8`–`x14`, `r` in `x16`, `x17`), wherever
they are fetched (`hf`), take the registers `r` to `polyMulR r`: `x8, x9, x10` the reduced product
(`polyMulRegs`, whose arithmetic is `polyMulRegs_spec`), `x11`–`x14` scratch, every other register
unchanged (`polyMulR_other`). `reach_polyMul` is the step; `polyMul_acc` the value it leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64

/-- The machine words of `poly_mul`. -/
noncomputable def polyMulWords : List (BitVec 32) :=
  [0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32, 0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32,
   0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32, 0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32,
   0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32, 0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32,
   0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32, 0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32,
   0xba0c0129#32, 0x9a1f014a#32]

/-- What `poly_mul` leaves in the registers `r'`, from `r`: `x8, x9, x10` the result of
`polyMulRegs` on `x8, x9, x10, x16, x17`, every register outside `x8`–`x14` unchanged. -/
noncomputable def PolyMulOut (r r' : BitVec 5 → BitVec 64) : Prop :=
  let o := polyMulRegs (r 8#5) (r 9#5) (r 10#5) (r 16#5) (r 17#5)
  r' 8#5 = o.1 ∧ r' 9#5 = o.2.1 ∧ r' 10#5 = o.2.2.1 ∧
    ∀ i : BitVec 5, (i.toNat < 8 ∨ 14 < i.toNat) → r' i = r i

/-- The accumulator `x8 + 2^64 x9 + 2^128 x10` of a register file. -/
noncomputable def accR (r : BitVec 5 → BitVec 64) : Nat :=
  (r 8#5).toNat + 2 ^ 64 * (r 9#5).toNat + 2 ^ 128 * (r 10#5).toNat

/-- `r = x16 + 2^64 x17`. -/
noncomputable def keyR (r : BitVec 5 → BitVec 64) : Nat := (r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat

/-! ## Instruction lemmas -/

/-! ## The step -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Ops
/-! # Named operations of the ChaCha20-Poly1305 AArch64 kernels, definitionally what the semantics computes

Shared by the seal (q724) and open (q725) kernel proofs. The symbolic executor (`Sym.lean`) states the
register results of a straight-line segment with these, over the entry values `s.vregs.regs k : BitVec 128`
and `s.regs.regs n : BitVec 64`; the math (`ChachaMath`, `PolyMath`) is stated about them.
Each definition is the semantics' own expression for the concrete instruction shape (copied from
`Arm64.execInstWithSvc` with the encoding's parameters), so the executor's soundness holds by `rfl`. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Kern

open Arm64

/-- 32-bit lane `j` of a vector. -/
noncomputable def lane32 (j : Nat) (v : BitVec 128) : BitVec 32 := v.extractLsb' (32 * j) 32

/-! ## Vector -/

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
noncomputable def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `SUB Vd.4S, Vn.4S, Vm.4S`. -/
noncomputable def sub4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a - b)

/-- `REV32 Vd.8H, Vn.8H`: swap the two 16-bit halves of each 32-bit lane. -/
noncomputable def rev32h (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (1#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0

/-- `USHR Vd.4S, Vn.4S, #k`. -/
noncomputable def ushr4s (k : Nat) (vn : BitVec 128) : BitVec 128 := mapSimdLanes true 32 vn (fun lane => lane >>> k)

/-- `SLI Vd.4S, Vn.4S, #k`: `d` the old destination, `vn` the source. -/
noncomputable def sli4s (k : Nat) (vn d : BitVec 128) : BitVec 128 :=
  let laneMask : BitVec 128 := (1#128 <<< 32) - 1#128
  zipSimdLanes true 32 vn d (fun a d =>
    let m : BitVec 128 := (laneMask <<< k) &&& laneMask
    let sh := (a <<< k) &&& laneMask
    (d &&& ~~~m) ||| (sh &&& m))

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #k`. -/
noncomputable def ext16 (vn vm : BitVec 128) (k : Nat) : BitVec 128 := ((vm ++ vn) >>> (k * 8)).truncate 128

/-- `ZIP1`/`ZIP2` (`hiHalf`) on `esize`-bit lanes, 128-bit vectors. -/
noncomputable def zipE (esize : Nat) (hiHalf : Bool) (vn vm : BitVec 128) : BitVec 128 :=
  let numLanes := 128 / esize
  let halfLanes := numLanes / 2
  Id.run do
    let mut acc : BitVec 128 := 0#128
    if !hiHalf then
      for i in [0:halfLanes] do
        let e0 := getSimdLane vn esize i
        let e1 := getSimdLane vm esize i
        acc := acc ||| (e0 <<< ((2 * i) * esize))
        acc := acc ||| (e1 <<< ((2 * i + 1) * esize))
    else
      for i in [0:halfLanes] do
        let e0 := getSimdLane vn esize (halfLanes + i)
        let e1 := getSimdLane vm esize (halfLanes + i)
        acc := acc ||| (e0 <<< ((2 * i) * esize))
        acc := acc ||| (e1 <<< ((2 * i + 1) * esize))
    return acc
/-- `ZIP1 .4S`. -/
noncomputable def zip1s (vn vm : BitVec 128) : BitVec 128 := zipE 32 false vn vm
/-- `ZIP2 .4S`. -/
noncomputable def zip2s (vn vm : BitVec 128) : BitVec 128 := zipE 32 true vn vm
/-- `ZIP1 .2D`. -/
noncomputable def zip1d (vn vm : BitVec 128) : BitVec 128 := zipE 64 false vn vm
/-- `ZIP2 .2D`. -/
noncomputable def zip2d (vn vm : BitVec 128) : BitVec 128 := zipE 64 true vn vm

/-- `DUP Vd.4S, Wn`. -/
noncomputable def dup4s (x : BitVec 64) : BitVec 128 :=
  let mask : BitVec 128 := (1#128 <<< 32) - 1#128
  mapSimdLanes true 32 0#128 (fun _ => (x.zeroExtend 128) &&& mask)

/-- `INS Vd.<T>[idx], Xn` / `MOV`: lane `idx` of `esize` bits of `d` replaced by the low bits of `x`. -/
noncomputable def insX (esize idx : Nat) (x : BitVec 64) (d : BitVec 128) : BitVec 128 :=
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  (d &&& ~~~(mask <<< (idx * esize))) ||| (((x.zeroExtend 128) &&& mask) <<< (idx * esize))

/-- `UMOV Wd, Vn.B[idx]` / `MOV Xd, Vn.D[idx]`: the lane, as a 64-bit value (before the `W` write). -/
noncomputable def umovL (esize idx : Nat) (v : BitVec 128) : BitVec 64 := (getSimdLane v esize idx).truncate 64

/-- `TBL Vd.16B, {Vn.16B}, Vm.16B` (one table register `t`, index vector `idx`). -/
noncomputable def tbl1 (t idx : BitVec 128) : BitVec 128 :=
  let tblByte (i : Nat) : BitVec 128 := (t >>> ((i % 16) * 8)) &&& 0xff#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:16] do
      let ix := ((idx >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 := if ix < 16 * 1 then tblByte ix else 0#128
      acc := acc ||| (b <<< (i * 8))
    return acc

/-! ## Scalar -/

/-- `MUL Xd, Xn, Xm` (`MADD` with `XZR`). -/
noncomputable def mulLo (x y : BitVec 64) : BitVec 64 := 0#64 + x * y
/-- `UMULH Xd, Xn, Xm`. -/
noncomputable def umulh (x y : BitVec 64) : BitVec 64 := (((x.zeroExtend 128) * (y.zeroExtend 128)) >>> 64).truncate 64

/-- `ADDS/ADCS/ADC/SUBS/SBCS` value: `AddWithCarry64 x y c`. -/
noncomputable def adcV (x y : BitVec 64) (c : Bool) : BitVec 64 := (AddWithCarry64 x y c).1
/-- The carry out of `AddWithCarry64 x y c`. -/
noncomputable def adcC (x y : BitVec 64) (c : Bool) : Bool := (AddWithCarry64 x y c).2.c

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64

/-- The vector with lanes `a` (lane 0, low bits), `b`, `c`, `d`. -/
noncomputable def v4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

/-! ## Bitwise operations -/

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

/-- The mask of one 32-bit lane. -/
noncomputable abbrev M32 : BitVec 128 := (1#128 <<< 32) - 1#128

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

/-- The `.Lrol8` table (`3,0,1,2, 7,4,5,6, 11,8,9,10, 15,12,13,14`) as a vector. -/
noncomputable def rol8C : BitVec 128 := 0x0e0d0c0f0a09080b0605040702010003#128

/-! ## `EXT` of a register with itself: lane rotations -/

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- `k` double rounds. -/
noncomputable def rounds (k : Nat) (st : List (BitVec 32)) : List (BitVec 32) := Nat.iterate innerBlock k st

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

/-- The sixteen bytes of `v`, least significant first. -/
noncomputable def vbytes (v : BitVec 128) : List (BitVec 8) := (List.range 16).map fun i => v.extractLsb' (8 * i) 8

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

/-- One `chacha_qr` of the source (rows A B C D, rotations by `sb`, `sd`). -/
noncomputable def qrH (sb sd : Nat) (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let A1 := add4s A B
  let D1 := rev32h (D ^^^ A1)
  let C1 := add4s C D1
  let B1 := B ^^^ C1
  let T := sli4s 12 B1 (ushr4s 20 B1)
  let A2 := add4s A1 T
  let D2 := tbl1 (D1 ^^^ A2) rol8C
  let C2 := add4s C1 D2
  let B2 := T ^^^ C2
  let B3 := sli4s 7 B2 (ushr4s 25 B2)
  (A2, ext16 B3 B3 sb, ext16 C2 C2 8, ext16 D2 D2 sd)

/-- One quarter round on four vertical blocks. -/
noncomputable def qr4 (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let A1 := add4s A B
  let D1 := rev32h (D ^^^ A1)
  let C1 := add4s C D1
  let B1 := B ^^^ C1
  let T := sli4s 12 B1 (ushr4s 20 B1)
  let A2 := add4s A1 T
  let D2 := tbl1 (D1 ^^^ A2) rol8C
  let C2 := add4s C1 D2
  let B2 := T ^^^ C2
  let B3 := sli4s 7 B2 (ushr4s 25 B2)
  (A2, B3, C2, D2)

/-- vertical double round on 16 registers -/
noncomputable def vdbl (R : List (BitVec 128)) : List (BitVec 128) :=
  let c0 := qr4 R[0]! R[4]! R[8]! R[12]!
  let c1 := qr4 R[1]! R[5]! R[9]! R[13]!
  let c2 := qr4 R[2]! R[6]! R[10]! R[14]!
  let c3 := qr4 R[3]! R[7]! R[11]! R[15]!
  let d0 := qr4 c0.1 c1.2.1 c2.2.2.1 c3.2.2.2
  let d1 := qr4 c1.1 c2.2.1 c3.2.2.1 c0.2.2.2
  let d2 := qr4 c2.1 c3.2.1 c0.2.2.1 c1.2.2.2
  let d3 := qr4 c3.1 c0.2.1 c1.2.2.1 c2.2.2.2
  [d0.1, d1.1, d2.1, d3.1, d3.2.1, d0.2.1, d1.2.1, d2.2.1, d2.2.2.1, d3.2.2.1, d0.2.2.1,
       d1.2.2.1, d1.2.2.2, d2.2.2.2, d3.2.2.2, d0.2.2.2]

/-- The rows of a 16-word state, one per register. -/
noncomputable def rows (st : List (BitVec 32)) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (v4 st[0]! st[1]! st[2]! st[3]!, v4 st[4]! st[5]! st[6]! st[7]!, v4 st[8]! st[9]! st[10]! st[11]!,
    v4 st[12]! st[13]! st[14]! st[15]!)

/-- The horizontal double round (`ext` rotations included). -/
noncomputable def dblH (R : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let r := qrH 4 12 R.1 R.2.1 R.2.2.1 R.2.2.2
  qrH 12 4 r.1 r.2.1 r.2.2.1 r.2.2.2

/-- Four 16-word states held vertically: register `i` holds word `i` of each, block `j` in lane `j`. -/
noncomputable def cols (s0 s1 s2 s3 : List (BitVec 32)) : List (BitVec 128) :=
  (List.range 16).map fun i => v4 s0[i]! s1[i]! s2[i]! s3[i]!

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The kernels' constants object. -/
noncomputable def kconstSym : String := "gen_crypto_chacha20_poly1305_armv8_linux_S:.rodata"

noncomputable def kconstData : SymDataInfo := bsslAeadData[13]'(by decide)

/-! ## One instruction, carrying `CodeLoaded` -/

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

noncomputable def proWords : List (BitVec 32) :=
  [0xa9bb7bfd#32, 0x910003fd#32, 0x6d0127e8#32, 0x6d022fea#32, 0x6d0337ec#32, 0x6d043fee#32]

/-- The 80-byte frame after the prologue: `x29, x30, d8, …, d15`. -/
noncomputable def saved (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : List (BitVec 8) :=
  unpack64 (r 29#5) ++ unpack64 (r 30#5) ++ unpack64 ((v 8#5).truncate 64) ++ unpack64 ((v 9#5).truncate 64) ++
    unpack64 ((v 10#5).truncate 64) ++ unpack64 ((v 11#5).truncate 64) ++ unpack64 ((v 12#5).truncate 64) ++
    unpack64 ((v 13#5).truncate 64) ++ unpack64 ((v 14#5).truncate 64) ++ unpack64 ((v 15#5).truncate 64)

noncomputable def epiWords : List (BitVec 32) :=
  [0x6d4127e8#32, 0x6d422fea#32, 0x6d4337ec#32, 0x6d443fee#32, 0xa8c57bfd#32, 0xd65f03c0#32]

/-- The vector registers after the epilogue's loads: `d8`–`d15` from `v0`'s low halves. -/
noncomputable def restV (v v0 : BitVec 5 → BitVec 128) : BitVec 5 → BitVec 128 :=
  let z := fun k : BitVec 5 => ((v0 k).truncate 64).zeroExtend 128
  upd (upd (upd (upd (upd (upd (upd (upd v 8#5 (z 8#5)) 9#5 (z 9#5)) 10#5 (z 10#5)) 11#5 (z 11#5))
    12#5 (z 12#5)) 13#5 (z 13#5)) 14#5 (z 14#5)) 15#5 (z 15#5)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The buffers after the first `j` bytes of `y` are written. -/
noncomputable def ioMid (b : IoBuf) (y : List (BitVec 8)) (j : Nat) : SepProp :=
  match b.mode with
  | .inPlace => b.out ↦ₛ (y.take j ++ b.o.drop j)
  | .separate ro => bytesIn ro b.inp b.x ∗ (b.out ↦ₛ (y.take j ++ b.o.drop j))
  | .overlap => ⌜False⌝

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.PolyRegs
/-! # Poly1305 register arithmetic of the AEAD kernels around `poly_mul`

`poly_add` (`adds x8, x8, m0; adcs x9, x9, m1; adc x10, x10, x15` with `x15 = 1`) adds a 16-byte
block and `2^128` exactly; the final reduction (`adds x11, x8, #5; sbcs x12, x9, -1; sbcs x13, x10, 3;
csel .. hs`) leaves `acc mod p` in its low 128 bits; `adds/adcs` with `s` gives the tag. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw Poly1305Boringssl

/-- The accumulator value of three limbs. -/
noncomputable def acc3 (a0 a1 a2 : BitVec 64) : Nat := a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

noncomputable def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
noncomputable def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | .ldp .W64 false rt1 rt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeReg64 rt1 (s.mem.read64 (evalAddrMode s addr).1)).writeReg64 rt2
      (s.mem.read64 ((evalAddrMode s addr).1 + 8#64))).advancePC
  | .stp .W64 rt1 rt2 addr =>
    (wbk (s.setMem ((s.mem.write64 (evalAddrMode s addr).1 (s.readReg64 rt1)).write64
      ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2))) (evalAddrMode s addr).2).advancePC
  | .str sz rt addr =>
    (wbk (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)))
      (evalAddrMode s addr).2).advancePC
  | .ldr w sz false rt addr =>
    ((wbk s (evalAddrMode s addr).2).writeReg w rt (s.mem.readSized sz false (evalAddrMode s addr).1)).advancePC
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
noncomputable def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | .ldp .W64 false _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 8 = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + 8#64) 8 = true
  | .stp .W64 _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 8 = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + 8#64) 8 = true
  | .str sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .ldr _ sz false _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | _ => True

/-- What every instruction of a block satisfies. -/
noncomputable def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

/-- The capability bits the ChaCha20-Poly1305 kernels use (Advanced SIMD only). -/
noncomputable abbrev kbits : List V2.HwcapBit :=
  [V2.Hwcap.FP, V2.Hwcap.ASIMD]

noncomputable def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | .system false _ => false
  | _ => true

/-- Every instruction of `is` needs only `kbits` and is not the `MIDR_EL1` read. -/
noncomputable def gateOk (is : List Instr) : Bool :=
  is.all fun i => (V2.baseReqs i).all (fun b => decide (b ∈ kbits)) && noMidr i

noncomputable def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
noncomputable def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

/-- The state after running a block. -/
noncomputable def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

noncomputable def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

noncomputable def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

noncomputable def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

noncomputable def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

/-- The `n` bytes at `b` may be read. -/
noncomputable def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
noncomputable def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

/-! ## The plain kernels' extra shapes -/

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK10Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Every heap satisfying `P` is below `2^48`. -/
noncomputable def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

end AeadNoLeaksK10Kern.W
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Blue
/-! # Open kernel: the run context and the state at each label

`chacha20_poly1305_open` (text offset `0x4140`, offsets below are from the function's start;
source `chacha20_poly1305_armv8.pl` lines 990–1640). Each label lemma proves `Reach … s c.Q` from
the label's invariant, citing the lemmas of the labels the code goes to next (q724's seal layout).

Open hashes the *input* (the ciphertext `x`) ahead of decrypting it: at the main loop head `k`
bytes are written and hashed; from the tails on, all whole 16-byte blocks of `x` are hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The run: the CPU, library environment, extern hooks, ghost, frame and entry state. -/
structure Ctx where
  cpu : V2.Cpu
  env : LibEnv
  ex : String → Option (State → State)
  g : KernelG
  R : SepProp
  s0 : State

namespace Ctx

variable (c : Ctx)

noncomputable abbrev p : Program := P c.env.pl c.ex
/-- The goal of every label lemma. -/
noncomputable abbrev Q : State → Prop := Done c.env.pl (kernelOpenSpec 80) c.g c.R c.s0
/-- The address of function offset `k`. -/
noncomputable def pcAt (k : Nat) : BitVec 64 := c.env.pl.base + BitVec.ofNat 64 (0x4140 + k)
noncomputable def n : Nat := c.g.io.x.length
/-- The ciphertext (input). -/
noncomputable def x : List (BitVec 8) := c.g.io.x
/-- The plaintext (output). -/
noncomputable def pt : List (BitVec 8) := chacha20Encrypt c.g.key 1#32 c.g.nonce c.g.io.x
noncomputable def kb (j : Nat) : List (BitVec 8) := chacha20Block c.g.key (BitVec.ofNat 32 j) c.g.nonce
noncomputable def rN : Nat := clamp (leBytesToNum ((c.kb 0).take 16))
noncomputable def sN : Nat := leBytesToNum (((c.kb 0).drop 16).take 16)
/-- The AD with its padding: what `.Lpoly_hash_ad_internal` hashes. -/
noncomputable def adP : List (BitVec 8) := c.g.ad ++ pad16 c.g.ad
noncomputable def sp1 : BitVec 64 := c.s0.sp - 80#64
noncomputable def data : BitVec 64 := c.s0.regs.regs 5#5
noncomputable def adPtr : BitVec 64 := c.s0.regs.regs 3#5
noncomputable def dataBytes : List (BitVec 8) := c.g.key ++ zeros 4 ++ c.g.nonce

/-- Memory owned besides the buffers and the AD: `data`, the saved frame, the lent data, `R`. -/
noncomputable def rest : SepProp :=
  (c.data ↦ₛ c.dataBytes) ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R

/-- Memory after the AD call, the first `k` plaintext bytes written. -/
noncomputable def memK (k : Nat) : SepProp :=
  ioMid c.g.io c.pt k ∗ argPost c.g.adAt c.adPtr c.g.ad ∗ c.rest

/-- Memory before the AD call: the AD bytes `bytesIn ro adPtr ad` carved out at entry (with `A`,
the rest of the input/output buffers, they give back `ioMid … 0 ∗ argPost …`), the lent data,
`data`, the saved frame, `R`. -/
noncomputable def memPre (ro : Bool) (A : SepProp) : SepProp :=
  (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∗
    (A ∗ (c.data ↦ₛ c.dataBytes) ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R)

end Ctx

/-- What holds for the whole run: the entry hypotheses of `codeOk_of`. -/
structure Hyp (c : Ctx) : Prop where
  entry : EntryOk c.cpu c.env c.ex (c.env.pl.base + BitVec.ofNat 64 0x4140) (kernelOpenSpec 80) c.g c.R c.s0
  within : c.s0.mem ⊨ UserSpace.within ((kernelOpenSpec 80).pre c.g c.s0 ∗ Lent c.env.pl) ∗ c.R

/-- 128-bit little-endian value of 16 bytes. -/
noncomputable def ofLe (bs : List (BitVec 8)) : BitVec 128 := BitVec.ofNat 128 (leBytesToNum bs)

/-- The lengths block `ad_len ‖ n` as `v31` holds it. -/
noncomputable def lenV (c : Ctx) : BitVec 128 := BitVec.ofNat 64 c.n ++ BitVec.ofNat 64 c.g.ad.length

/-- Registers and memory facts that hold at every label after the prologue. -/
structure Fix (c : Ctx) (s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  sp : s.sp = c.sp1
  x5 : s.regs.regs 5#5 = c.data
  x15 : s.regs.regs 15#5 = 1#64
  cs : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → s.regs.regs k = c.s0.regs.regs k
  v31 : s.vregs.regs 31#5 = lenV c

/-- After the AD call: the Poly1305 key in `x16, x17` and `v27`, the accumulator `x8–x10`
congruent to `accumulate r 0 (adP ++ msg)`. -/
structure Poly (c : Ctx) (msg : List (BitVec 8)) (s : State) : Prop where
  key : keyR s.regs.regs = c.rN
  k16 : (s.regs.regs 16#5).toNat < 2 ^ 60
  k17 : (s.regs.regs 17#5).toNat < 2 ^ 60
  v27 : s.vregs.regs 27#5 = BitVec.ofNat 128 c.sN
  a10 : (s.regs.regs 10#5).toNat ≤ 4
  acc : accR s.regs.regs % p1305 = accumulate c.rN 0 (c.adP ++ msg) % p1305

/-- The whole 16-byte blocks of the ciphertext. -/
noncomputable def Ctx.xw (c : Ctx) : List (BitVec 8) := c.x.take (16 * (c.n / 16))

/-! ## The labels -/

/-- `0xe70` (finalize): all of `x ++ pad16 x` hashed; plaintext written. -/
structure FinInv (c : Ctx) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xe70
  poly : Poly c (c.x ++ pad16 c.x) s
  mem : s.mem ⊨ c.memK c.n

/-- `0xda8` (the last partial block): `k = 16 ⌊n/16⌋` bytes written, all whole blocks hashed,
`v0` the next 16 keystream bytes (when `k < n`). -/
structure T16Inv (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xda8
  k16 : k % 16 = 0
  k_le : k ≤ c.n
  lt : c.n - k < 16
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  v0 : k < c.n → vbytes (s.vregs.regs 0#5) = ((c.kb (1 + k / 64)).drop (k % 64)).take 16
  poly : Poly c c.xw s
  mem : s.mem ⊨ c.memK k

/-- `0xd80` (16-byte store loop): `k % 16 = 0`, the rest of the input within the current block; rows
`v0, v5, v10, v15` hold that block from byte `k % 64` on; all whole blocks hashed. -/
structure T64Inv (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xd80
  k16 : k % 16 = 0
  k_le : k ≤ c.n
  lt : c.n - k + k % 64 ≤ 64
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  rows : k < c.n → ∀ r, r < 4 - (k % 64) / 16 →
    vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r))) = ((c.kb (1 + k / 64)).drop (k % 64 + 16 * r)).take 16
  poly : Poly c c.xw s
  mem : s.mem ⊨ c.memK k

/-- The constant rows of the state: `"expand 32-byte k"`, the key halves, counter 0 and nonce. -/
noncomputable def sigmaV : BitVec 128 := 0x6b20657479622d323320646e61707865#128
noncomputable def keyV1 (c : Ctx) : BitVec 128 := ofLe (c.g.key.take 16)
noncomputable def keyV2 (c : Ctx) : BitVec 128 := ofLe (c.g.key.drop 16)
noncomputable def ctrV (c : Ctx) : BitVec 128 := ofLe (zeros 4 ++ c.g.nonce)

/-- `0x110` (main loop head) and `0x674` (`.Lopen_tail`, `tail = true`, fewer than 192 bytes left):
`k` (a multiple of 320) bytes written and hashed, `x3 = inp + k`, `INC` the next four counters. -/
structure MainInv (c : Ctx) (k : Nat) (tail : Bool) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt (if tail then 0x674 else 0x110)
  k320 : k % 320 = 0
  k_le : k ≤ c.n
  rem : tail = true → c.n - k < 192
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k
  v24 : s.vregs.regs 24#5 = sigmaV
  v25 : s.vregs.regs 25#5 = v4 (BitVec.ofNat 32 (1 + k / 64)) (BitVec.ofNat 32 (2 + k / 64))
    (BitVec.ofNat 32 (3 + k / 64)) (BitVec.ofNat 32 (4 + k / 64))
  v26 : s.vregs.regs 26#5 = rol8C
  v28 : s.vregs.regs 28#5 = keyV1 c
  v29 : s.vregs.regs 29#5 = keyV2 c
  v30 : s.vregs.regs 30#5 = ctrV c
  poly : Poly c (c.x.take k) s
  mem : s.mem ⊨ c.memK k

/-- Before the AD call, after the prologue and the set-up at `0x18–0x44`: `x0–x4` as on entry,
the accumulator zero, `v24–v27` the constant table, `v28–v30` the state rows, `v31` the lengths. -/
structure PreInv (c : Ctx) (off : Nat) (ro : Bool) (A : SepProp) (s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  pc : s.pc = c.pcAt off
  sp : s.sp = c.sp1
  x0 : s.regs.regs 0#5 = c.g.io.out
  x1 : s.regs.regs 1#5 = c.g.io.inp
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 c.n
  x3 : s.regs.regs 3#5 = c.adPtr
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 c.g.ad.length
  x5 : s.regs.regs 5#5 = c.data
  x8 : s.regs.regs 8#5 = 0#64
  x9 : s.regs.regs 9#5 = 0#64
  x10 : s.regs.regs 10#5 = 0#64
  x15 : s.regs.regs 15#5 = 1#64
  cs : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → s.regs.regs k = c.s0.regs.regs k
  v24 : s.vregs.regs 24#5 = sigmaV
  v25 : s.vregs.regs 25#5 = v4 1#32 2#32 3#32 4#32
  v26 : s.vregs.regs 26#5 = rol8C
  v27 : s.vregs.regs 27#5 = 0x0ffffffc0ffffffc0ffffffc0fffffff#128
  v28 : s.vregs.regs 28#5 = keyV1 c
  v29 : s.vregs.regs 29#5 = keyV2 c
  v30 : s.vregs.regs 30#5 = ctrV c
  v31 : s.vregs.regs 31#5 = lenV c
  adLen : c.g.ad.length < 2 ^ 64
  adB : AeadNoLeaksK10Kern.W.Bnd (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl)
  adBack : bytesIn ro c.adPtr c.g.ad ∗ A ⊢ ioMid c.g.io c.pt 0 ∗ argPost c.g.adAt c.adPtr c.g.ad
  mem : s.mem ⊨ c.memPre ro A

/-! ## Continuations: "from every state satisfying the label's invariant the run reaches `c.Q`" -/

noncomputable def KFin (c : Ctx) : Prop := ∀ s, FinInv c s → Reach c.cpu c.p s c.Q
noncomputable def KT16 (c : Ctx) : Prop := ∀ k s, T16Inv c k s → Reach c.cpu c.p s c.Q
noncomputable def KT64 (c : Ctx) : Prop := ∀ k s, T64Inv c k s → Reach c.cpu c.p s c.Q
noncomputable def KTail (c : Ctx) : Prop := ∀ k s, MainInv c k true s → Reach c.cpu c.p s c.Q
noncomputable def KMain (c : Ctx) : Prop := ∀ k s, MainInv c k false s → Reach c.cpu c.p s c.Q
noncomputable def KKey (c : Ctx) : Prop := ∀ ro A s, PreInv c 0x48 ro A s → 128 < c.n → Reach c.cpu c.p s c.Q
noncomputable def K128 (c : Ctx) : Prop := ∀ ro A s, PreInv c 0xf3c ro A s → c.n ≤ 128 → Reach c.cpu c.p s c.Q

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinAChain
/-! Generated by `gen.py`: segment `FinA`, function offsets 0xe70 to 0xe84 of
`chacha20_poly1305_open` (text offsets 0x4fb0 to 0x4fc4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wFinA : List (BitVec 32) := [0x4e083feb#32, 0x4e183fec#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iFinA : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x1f#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x1f#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw

/-! ## Operations not in `Ops.lean` -/

/-- `EXTR Xd, Xn, Xm, #lsb`. -/
noncomputable def extr64 (a b : BitVec 64) (lsb : Nat) : BitVec 64 := ((a ++ b) >>> (lsb % 64)).truncate 64

/-- `CSEL Xd, Xa, Xb, cc` under the flags of `AddWithCarry64 x y c`. -/
noncomputable def cselF (cc : CondCode) (x y : BitVec 64) (c : Bool) (a b : BitVec 64) : BitVec 64 :=
  if ConditionHolds cc (AddWithCarry64 x y c).2 = true then a else b

/-- `LDRB Wt, [..]`: the byte at `a`, zero-extended, as written to a `W` register. -/
noncomputable def ldb (m : Memory) (a : BitVec 64) : BitVec 64 := ((m.readSized .B8 false a).truncate 32).zeroExtend 64

/-- `UMOV Wd, Vn.<T>[idx]`: the lane, as written to a `W` register. -/
noncomputable def umovW (esize idx : Nat) (v : BitVec 128) : BitVec 64 := ((umovL esize idx v).truncate 32).zeroExtend 64

/-- `INS Vd.<T>[dst], Vn.<T>[src]`: lane `dst` of `d` replaced by lane `src` of `vn`. -/
noncomputable def insE (esize dst src : Nat) (vn d : BitVec 128) : BitVec 128 :=
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  (d &&& ~~~(mask <<< (dst * esize))) ||| (getSimdLane vn esize src <<< (dst * esize))

namespace T

mutual
/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | not (a : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | extr (a b : A) (k : Nat)
  | mul (a b : A)
  | umulh (a b : A)
  | adc (a b : A) (c : C)
  | csel (cc : CondCode) (x y : A) (c : C) (a b : A)
  | ld (m : M) (a : A)
  | ldb (m : M) (a : A)
  | lane (esize idx : Nat) (e : E)
  | lanew (esize idx : Nat) (e : E)
/-- Carries. -/
inductive C where
  | lit (b : Bool)
  | entry
  | carry (x y : A) (c : C)
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | lit (v : BitVec 128)
  | xor (a b : E)
  | and (a b : E)
  | or (a b : E)
  | not (a : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev32h (a : E)
  | ushr4s (k : Nat) (a : E)
  | sli4s (k : Nat) (a d : E)
  | ext16 (a b : E) (k : Nat)
  | zip (esize : Nat) (hi : Bool) (a b : E)
  | tbl1 (t idx : E)
  | dup4s (x : A)
  | insX (esize idx : Nat) (x : A) (d : E)
  | insE (esize dst src : Nat) (n d : E)
  | q (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
  | w64 (m : M) (a : A) (x : A)
  | w8 (m : M) (a : A) (x : A)
end

deriving instance DecidableEq for A, C, E, M

mutual
noncomputable def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .not a => ~~~(a.den s)
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .extr a b k => extr64 (a.den s) (b.den s) k
  | .mul a b => mulLo (a.den s) (b.den s)
  | .umulh a b => umulh (a.den s) (b.den s)
  | .adc a b c => adcV (a.den s) (b.den s) (c.den s)
  | .csel cc x y c a b => cselF cc (x.den s) (y.den s) (c.den s) (a.den s) (b.den s)
  | .ld m a => (m.den s).read64 (a.den s)
  | .ldb m a => ldb (m.den s) (a.den s)
  | .lane esize idx e => umovL esize idx (e.den s)
  | .lanew esize idx e => umovW esize idx (e.den s)
noncomputable def C.den (s : State) : C → Bool
  | .lit b => b
  | .entry => s.pstate.c
  | .carry x y c => adcC (x.den s) (y.den s) (c.den s)
noncomputable def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .lit v => v
  | .xor a b => a.den s ^^^ b.den s
  | .and a b => a.den s &&& b.den s
  | .or a b => a.den s ||| b.den s
  | .not a => ~~~(a.den s)
  | .add4s a b => add4s (a.den s) (b.den s)
  | .sub4s a b => sub4s (a.den s) (b.den s)
  | .rev32h a => rev32h (a.den s)
  | .ushr4s k a => ushr4s k (a.den s)
  | .sli4s k a d => sli4s k (a.den s) (d.den s)
  | .ext16 a b k => ext16 (a.den s) (b.den s) k
  | .zip esize hi a b => zipE esize hi (a.den s) (b.den s)
  | .tbl1 t idx => tbl1 (t.den s) (idx.den s)
  | .dup4s x => dup4s (x.den s)
  | .insX esize idx x d => insX esize idx (x.den s) (d.den s)
  | .insE esize dst src n d => AeadNoLeaksK10Kern.insE esize dst src (n.den s) (d.den s)
  | .q m a => (m.den s).read128 (a.den s)
noncomputable def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
  | .w64 m a x => (m.den s).write64 (a.den s) (x.den s)
  | .w8 m a x => (m.den s).writeSized .B8 (a.den s) (x.den s)
end

/-- The symbolic state. -/
structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- the flags are those of `AddWithCarry64 x y c`, or (`none`) the entry flags -/
  f : Option (A × A × C)

noncomputable def init : SSt := ⟨.v, .reg, .init, none⟩

noncomputable def flagsDen (s : State) : Option (A × A × C) → PState
  | none => s.pstate
  | some (x, y, c) => (AddWithCarry64 (x.den s) (y.den s) (c.den s)).2

noncomputable def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
noncomputable def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }
noncomputable def SSt.setF (σ : SSt) (t : A × A × C) : SSt := { σ with f := some t }
noncomputable def SSt.setM (σ : SSt) (m : M) : SSt := { σ with m := m }

/-- The carry flag, as a carry expression. -/
noncomputable def SSt.cin (σ : SSt) : C :=
  match σ.f with
  | none => .entry
  | some (x, y, c) => .carry x y c

/-- Reading a general register (`XZR` reads `0`). -/
noncomputable def rdX (σ : SSt) : Reg → Option A
  | .gpr n => if n = 31#5 then none else some (σ.x n)
  | .xzr => some (.lit 0#64)
  | .sp => some .sp

/-- Writing a general register (`XZR` ignores the write). -/
noncomputable def wrX (σ : SSt) (r : Reg) (a : A) : Option SSt :=
  match r with
  | .gpr n => if n = 31#5 then none else some (σ.setX n a)
  | .xzr => some σ
  | .sp => none

/-- `b + off`, without a `+ 0`. -/
noncomputable def addOff (b : A) (off : BitVec 64) : A := if off = 0#64 then b else .add b off

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

/-! ## Vector instructions -/

noncomputable def sThree (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) (σ : SSt) : Option SSt :=
  match q, u, size, opc with
  | true, true, 0#2, 3#5 => some (σ.setV rd (if rn = rm then .lit 0#128 else .xor (σ.v rn) (σ.v rm)))
  | true, false, 0#2, 3#5 => some (σ.setV rd (.and (σ.v rn) (σ.v rm)))
  | true, false, 2#2, 3#5 => some (σ.setV rd (if rn = rm then σ.v rn else .or (σ.v rn) (σ.v rm)))
  | true, false, 2#2, 16#5 => some (σ.setV rd (.add4s (σ.v rn) (σ.v rm)))
  | true, true, 2#2, 16#5 => some (σ.setV rd (.sub4s (σ.v rn) (σ.v rm)))
  | _, _, _, _ => none

noncomputable def sTwo (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (σ : SSt) : Option SSt :=
  match q, u, size, opc with
  | true, true, 0#2, 5#5 => some (σ.setV rd (.not (σ.v rn)))
  | true, true, 1#2, 0#5 => some (σ.setV rd (.rev32h (σ.v rn)))
  | _, _, _, _ => none

noncomputable def sShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) (σ : SSt) :
    Option SSt :=
  match q, op, immh, immb, opc with
  | true, true, 5#4, 4#3, 0#5 => some (σ.setV rd (.ushr4s 20 (σ.v rn)))
  | true, true, 4#4, 7#3, 0#5 => some (σ.setV rd (.ushr4s 25 (σ.v rn)))
  | true, true, 5#4, 4#3, 10#5 => some (σ.setV rd (.sli4s 12 (σ.v rn) (σ.v rd)))
  | true, true, 4#4, 7#3, 10#5 => some (σ.setV rd (.sli4s 7 (σ.v rn) (σ.v rd)))
  | _, _, _, _, _ => none

noncomputable def sExt (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (σ : SSt) : Option SSt :=
  if q then some (σ.setV rd (.ext16 (σ.v rn) (σ.v rm) imm4.toNat)) else none

noncomputable def sPerm (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) (σ : SSt) :
    Option SSt :=
  match q, size, opc with
  | true, 2#2, 3#3 => some (σ.setV rd (.zip 32 false (σ.v rn) (σ.v rm)))
  | true, 2#2, 7#3 => some (σ.setV rd (.zip 32 true (σ.v rn) (σ.v rm)))
  | true, 3#2, 3#3 => some (σ.setV rd (.zip 64 false (σ.v rn) (σ.v rm)))
  | true, 3#2, 7#3 => some (σ.setV rd (.zip 64 true (σ.v rn) (σ.v rm)))
  | _, _, _ => none

noncomputable def sTbl (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool) (rn rd : BitVec 5) (σ : SSt) :
    Option SSt :=
  match q, len, isTbx with
  | true, 0#2, false => some (σ.setV rd (.tbl1 (σ.v rn) (σ.v rm)))
  | _, _, _ => none

noncomputable def sIns (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (σ : SSt) : Option SSt :=
  match q, op, imm5, imm4 with
  | false, false, 1#5, 7#4 => wrX σ (Reg.fromZRBits rd) (.lanew 8 0 (σ.v rn))
  | true, false, 8#5, 7#4 => wrX σ (Reg.fromZRBits rd) (.lane 64 0 (σ.v rn))
  | true, false, 24#5, 7#4 => wrX σ (Reg.fromZRBits rd) (.lane 64 1 (σ.v rn))
  | true, false, 1#5, 3#4 => (rdX σ (Reg.fromZRBits rn)).map fun a => σ.setV rd (.insX 8 0 a (σ.v rd))
  | true, false, 4#5, 3#4 => (rdX σ (Reg.fromZRBits rn)).map fun a => σ.setV rd (.insX 32 0 a (σ.v rd))
  | true, false, 8#5, 3#4 => (rdX σ (Reg.fromZRBits rn)).map fun a => σ.setV rd (.insX 64 0 a (σ.v rd))
  | true, false, 24#5, 3#4 => (rdX σ (Reg.fromZRBits rn)).map fun a => σ.setV rd (.insX 64 1 a (σ.v rd))
  | true, false, 4#5, 1#4 => (rdX σ (Reg.fromZRBits rn)).map fun a => σ.setV rd (.dup4s a)
  | true, true, 4#5, 0#4 => some (σ.setV rd (.insE 32 0 0 (σ.v rn) (σ.v rd)))
  | _, _, _, _ => none

/-! ## Integer instructions -/

noncomputable def sCarry (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (σ : SSt) : Option SSt :=
  match w with
  | .W64 => (rdX σ rn).bind fun a => (rdX σ rm).bind fun b =>
    match op with
    | .ADD => wrX σ rd (.adc a b σ.cin)
    | .ADDS => (wrX σ rd (.adc a b σ.cin)).map (·.setF (a, b, σ.cin))
    | .SUB => wrX σ rd (.adc a (.not b) σ.cin)
    | .SUBS => (wrX σ rd (.adc a (.not b) σ.cin)).map (·.setF (a, .not b, σ.cin))
  | .W32 => none

noncomputable def sAddShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) (σ : SSt) :
    Option SSt :=
  match w, sh, amt with
  | .W64, .LSL, 0 => (rdX σ rn).bind fun a => (rdX σ rm).bind fun b =>
    match op with
    | .ADD => wrX σ rd (.addr a b)
    | .ADDS => (wrX σ rd (.adc a b (.lit false))).map (·.setF (a, b, .lit false))
    | .SUB => wrX σ rd (.sub a b)
    | .SUBS => (wrX σ rd (.sub a b)).map (·.setF (a, .not b, .lit true))
  | _, _, _ => none

noncomputable def sImm (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) (sh : Bool) (σ : SSt) : Option SSt :=
  match w, sh with
  | .W64, false => (rdX σ rn).bind fun a =>
    match op with
    | .ADD => wrX σ rd (.add a (imm.zeroExtend 64))
    | .ADDS => (wrX σ rd (.adc a (.lit (imm.zeroExtend 64)) (.lit false))).map
        (·.setF (a, .lit (imm.zeroExtend 64), .lit false))
    | .SUB => wrX σ rd (.sub a (.lit (imm.zeroExtend 64)))
    | .SUBS => (wrX σ rd (.sub a (.lit (imm.zeroExtend 64)))).map
        (·.setF (a, .not (.lit (imm.zeroExtend 64)), .lit true))
  | _, _ => none

noncomputable def sLogImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) (σ : SSt) : Option SSt :=
  match w, op, rn with
  | .W64, .AND, rn => (rdX σ rn).bind fun a => wrX σ rd (.and a (.lit mask))
  | .W64, .ORR, .xzr => wrX σ rd (.lit mask)
  | _, _, _ => none

noncomputable def sLogShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) (σ : SSt) :
    Option SSt :=
  match w, op, rn, sh, amt with
  | .W64, .ORR, .xzr, .LSL, 0 => (rdX σ rm).bind fun b => wrX σ rd b
  | _, _, _, _, _ => none

noncomputable def sMovz (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm : BitVec 16) (hw : Nat) (σ : SSt) : Option SSt :=
  match w, op with
  | .W64, .MOVZ => wrX σ rd (.lit ((imm.zeroExtend 64) <<< hw))
  | _, _ => none

noncomputable def sBf (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (immr imms : Nat) (σ : SSt) : Option SSt :=
  match w, op, imms with
  | .W64, .UBFM, 63 => if immr < 64 then (rdX σ rn).bind fun a => wrX σ rd (.lsr a immr) else none
  | _, _, _ => none

noncomputable def sExtr (w : RegWidth) (rd rn rm : Reg) (lsb : Nat) (σ : SSt) : Option SSt :=
  match w with
  | .W64 => (rdX σ rn).bind fun a => (rdX σ rm).bind fun b => wrX σ rd (.extr a b lsb)
  | .W32 => none

noncomputable def sDp3 (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg) (σ : SSt) : Option SSt :=
  match w, op, ra with
  | .W64, .MADD, .xzr => (rdX σ rn).bind fun a => (rdX σ rm).bind fun b => wrX σ rd (.mul a b)
  | .W64, .UMULH, .xzr => (rdX σ rn).bind fun a => (rdX σ rm).bind fun b => wrX σ rd (.umulh a b)
  | _, _, _ => none

noncomputable def sCsel (w : RegWidth) (op : CondSelectOp) (rd rn rm : Reg) (cc : CondCode) (σ : SSt) : Option SSt :=
  match w, op, σ.f with
  | .W64, .CSEL, some (x, y, c) =>
    (rdX σ rn).bind fun a => (rdX σ rm).bind fun b => wrX σ rd (.csel cc x y c a b)
  | _, _, _ => none

/-! ## Memory instructions -/

noncomputable def sLdp (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) (σ : SSt) : Option SSt :=
  match w, signed, addr with
  | .W64, false, .Offset (.gpr n) off =>
    if n = 31#5 then none else
      (wrX σ rt1 (.ld σ.m (addOff (σ.x n) off))).bind fun σ1 =>
        wrX σ1 rt2 (.ld σ.m (.add (addOff (σ.x n) off) 8#64))
  | .W64, false, .PostIndex (.gpr n) off =>
    if n = 31#5 then none else
      (wrX σ (.gpr n) (.add (σ.x n) off)).bind fun σ0 =>
        (wrX σ0 rt1 (.ld σ.m (σ.x n))).bind fun σ1 => wrX σ1 rt2 (.ld σ.m (.add (σ.x n) 8#64))
  | _, _, _ => none

noncomputable def sStp (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode) (σ : SSt) : Option SSt :=
  match w, addr with
  | .W64, .Offset (.gpr n) off =>
    if n = 31#5 then none else
      (rdX σ rt1).bind fun a => (rdX σ rt2).bind fun b =>
        some (σ.setM (.w64 (.w64 σ.m (addOff (σ.x n) off) a) (.add (addOff (σ.x n) off) 8#64) b))
  | .W64, .PostIndex (.gpr n) off =>
    if n = 31#5 then none else
      (rdX σ rt1).bind fun a => (rdX σ rt2).bind fun b =>
        wrX (σ.setM (.w64 (.w64 σ.m (σ.x n) a) (.add (σ.x n) 8#64) b)) (.gpr n) (.add (σ.x n) off)
  | _, _ => none

noncomputable def sLdr (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode) (σ : SSt) :
    Option SSt :=
  match w, sz, signed, addr with
  | .W64, .X64, false, .Offset (.gpr n) off =>
    if n = 31#5 then none else wrX σ rt (.ld σ.m (addOff (σ.x n) off))
  | .W32, .B8, false, .PreIndex (.gpr n) off =>
    if n = 31#5 then none else
      (wrX σ (.gpr n) (.add (σ.x n) off)).bind fun σ0 => wrX σ0 rt (.ldb σ.m (.add (σ.x n) off))
  | _, _, _, _ => none

noncomputable def sStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) (σ : SSt) : Option SSt :=
  match sz, addr with
  | .B8, .PostIndex (.gpr n) off =>
    if n = 31#5 then none else
      (rdX σ rt).bind fun a => wrX (σ.setM (.w8 σ.m (σ.x n) a)) (.gpr n) (.add (σ.x n) off)
  | _, _ => none

/-- `ld1 {vt.16b, …}` (`k` registers from `b + off`, reading the memory `m`). -/
noncomputable def ldRegs (m : M) : Nat → BitVec 5 → A → BitVec 64 → SSt → SSt
  | 0, _, _, _, σ => σ
  | k + 1, vt, b, off, σ => ldRegs m k (vt + 1#5) b (off + 16#64) (σ.setV vt (.q m (addOff b off)))

/-- `st1 {vt.16b, …}` (`k` registers with values `vals` to `b + off`). -/
noncomputable def stRegs (vals : BitVec 5 → E) : Nat → BitVec 5 → A → BitVec 64 → M → M
  | 0, _, _, _, m => m
  | k + 1, vt, b, off, m => stRegs vals k (vt + 1#5) b (off + 16#64) (.w128 m (addOff b off) (vals vt))

noncomputable def sMulti (isLoad q : Bool) (nregs : Nat) (rn : Reg) (postIdx : Bool) (rm vt : BitVec 5) (σ : SSt) :
    Option SSt :=
  match isLoad, q, rn, postIdx with
  | true, true, .gpr n, false =>
    if n = 31#5 then none else some (ldRegs σ.m nregs vt (σ.x n) 0#64 σ)
  | true, true, .gpr n, true =>
    if n = 31#5 ∨ rm ≠ 31#5 then none else
      wrX (ldRegs σ.m nregs vt (σ.x n) 0#64 σ) (.gpr n) (.add (σ.x n) (BitVec.ofNat 64 (nregs * 16)))
  | false, true, .gpr n, true =>
    if n = 31#5 ∨ rm ≠ 31#5 then none else
      wrX (σ.setM (stRegs σ.v nregs vt (σ.x n) 0#64 σ.m)) (.gpr n) (.add (σ.x n) (BitVec.ofNat 64 (nregs * 16)))
  | _, _, _, _ => none

/-! ## One instruction, a block -/

/-- One instruction; `none` on a shape that is not supported. -/
noncomputable def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .simdThreeSame q u size rm opc rn rd => sThree q u size rm opc rn rd σ
  | .simdTwoRegMisc q u size opc rn rd => sTwo q u size opc rn rd σ
  | .simdImmShift q op immh immb opc rn rd => sShift q op immh immb opc rn rd σ
  | .simdExt q rm imm4 rn rd => sExt q rm imm4 rn rd σ
  | .simdPermute q size rm opc rn rd => sPerm q size rm opc rn rd σ
  | .simdTbl q rm len isTbx rn rd => sTbl q rm len isTbx rn rd σ
  | .simdInsDup q op imm5 imm4 rn rd => sIns q op imm5 imm4 rn rd σ
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt => sMulti isLoad q nregs rn postIdx rm vt σ
  | .addSubCarry w op rd rn rm => sCarry w op rd rn rm σ
  | .addSubShift w op rd rn rm sh amt => sAddShift w op rd rn rm sh amt σ
  | .addSubImm w op rd rn imm sh => sImm w op rd rn imm sh σ
  | .logicalImm w op rd rn mask => sLogImm w op rd rn mask σ
  | .logicalShift w op rd rn rm sh amt => sLogShift w op rd rn rm sh amt σ
  | .moveWide w op rd imm hw => sMovz w op rd imm hw σ
  | .bitfield w op rd rn immr imms => sBf w op rd rn immr imms σ
  | .extr w rd rn rm lsb => sExtr w rd rn rm lsb σ
  | .dataProc3 w op rd rn rm ra => sDp3 w op rd rn rm ra σ
  | .condSelect w op rd rn rm cc => sCsel w op rd rn rm cc σ
  | .nop => some σ
  | .ldp w signed rt1 rt2 addr => sLdp w signed rt1 rt2 addr σ
  | .stp w rt1 rt2 addr => sStp w rt1 rt2 addr σ
  | .ldr w sz signed rt addr => sLdr w sz signed rt addr σ
  | .str sz rt addr => sStr sz rt addr σ
  | _ => none

noncomputable def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

noncomputable def snap (σ : SSt) : List E × List A × M × Option (A × A × C) :=
  ((List.range 32).map (fun k => σ.v (BitVec.ofNat 5 k)), (List.range 32).map (fun k => σ.x (BitVec.ofNat 5 k)),
    σ.m, σ.f)

/-- Staged instances: a direct search for the four-fold product fails on this toolchain. -/
noncomputable instance decEqFlags : DecidableEq (Option (A × A × C)) := inferInstance
noncomputable instance decEqMF : DecidableEq (M × Option (A × A × C)) := inferInstance
noncomputable instance decEqXMF : DecidableEq (List A × M × Option (A × A × C)) := inferInstance
noncomputable instance decEqSnap : DecidableEq (List E × List A × M × Option (A × A × C)) := inferInstance
noncomputable instance decEqSnapO : DecidableEq (Option (List E × List A × M × Option (A × A × C))) := inferInstance

end T
end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinA`
(function offsets 0xe70 to 0xe84 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.FinASeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.v 31#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 31#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false)))),
  (.lane 64 0 (.v 31#5)),
  (.lane 64 1 (.v 31#5)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.v 31#5)), (.carry (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iFinA T.init).getD T.init

end AeadNoLeaksK10Kern.FinASeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinCChain
/-! Generated by `gen.py`: segment `FinC`, function offsets 0xeec to 0xf24 of
`chacha20_poly1305_open` (text offsets 0x502c to 0x5064). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wFinC : List (BitVec 32) := [0xcb0f03ec#32, 0xb24007ed#32, 0xb100150b#32, 0xfa0c012c#32, 0xfa0d014d#32, 0x9a882168#32, 0x9a892189#32, 0x9a8a21aa#32, 0x4e083f6b#32, 0x4e183f6c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32, 0xa90024a8#32]
noncomputable def iFinC : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) 0x0000000000000003#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x08#5) 0x005#12 false) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x08#5) (Arm64.CondCode.CS)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5) (Arm64.CondCode.CS)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.CondCode.CS)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x1b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x1b#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x05#5) 0x0000000000000000#64)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinCRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinC`
(function offsets 0xeec to 0xf24 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.FinCSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)),
  (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))),
  (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)))) (.reg 10#5)) (.reg 15#5) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)))),
  (.lane 64 0 (.v 27#5)),
  (.lane 64 1 (.v 27#5)),
  (.adc (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)))),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w64 (.w64 .init (.reg 5#5) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))) (.add (.reg 5#5) 8#64) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))))
noncomputable def F : Option (T.A × T.A × T.C) := some ((.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)), (.lane 64 1 (.v 27#5)), (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iFinC T.init).getD T.init

end AeadNoLeaksK10Kern.FinCSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KFChain
/-! Generated by `gen.py`: segment `KF`, function offsets 0xf0 to 0x108 of
`chacha20_poly1305_open` (text offsets 0x4230 to 0x4248). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKF : List (BitVec 32) := [0x4eb88400#32, 0x4ebc84a5#32, 0x4e3b1c00#32, 0x4e083c10#32, 0x4e183c11#32, 0x4ea51cbb#32]
noncomputable def iKF : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x1b#5 0x03#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x1b#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KFRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KF`
(function offsets 0xf0 to 0x108 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KFSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5)),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.lane 64 0 (.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5))),
  (.lane 64 1 (.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5))),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iKF T.init).getD T.init

end AeadNoLeaksK10Kern.KFSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KMChain
/-! Generated by `gen.py`: segment `KM`, function offsets 0x10c to 0x110 of
`chacha20_poly1305_open` (text offsets 0x424c to 0x4250). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKM : List (BitVec 32) := [0xaa0103e3#32]
noncomputable def iKM : List Instr :=
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KMRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KM`
(function offsets 0x10c to 0x110 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KMSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 1#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iKM T.init).getD T.init

end AeadNoLeaksK10Kern.KMSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KSChain
/-! Generated by `gen.py`: segment `KS`, function offsets 0x48 to 0x60 of
`chacha20_poly1305_open` (text offsets 0x4188 to 0x41a0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKS : List (BitVec 32) := [0x4eb81f00#32, 0x4ebc1f85#32, 0x4ebd1faa#32, 0x4ebe1fcf#32, 0xd2800146#32, 0xd503201f#32]
noncomputable def iKS : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x0f#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x000a#16 0) ::
  (Arm64.Instr.nop) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KSRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KS`
(function offsets 0x48 to 0x60 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KSSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 24#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 28#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 29#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 30#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.lit (((0x000a#16).zeroExtend 64) <<< 0)),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iKS T.init).getD T.init

end AeadNoLeaksK10Kern.KSSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KeyRoundChain
/-! Generated by `gen.py`: segment `KeyRound`, function offsets 0x60 to 0xec of
`chacha20_poly1305_open` (text offsets 0x41a0 to 0x422c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKeyRound : List (BitVec 32) := [0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0a414a#32, 0x6e0f61ef#32, 0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0a414a#32, 0x6e0f21ef#32, 0xf10004c6#32]
noncomputable def iKeyRound : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KeyRoundRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KeyRound`
(function offsets 0x60 to 0xec of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `KeyRoundSeg.P<k>` (`iKeyRoundP<k>`, function offsets 0x60, 0x98, 0xdc); `KeyRoundSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `KeyRound`: function offsets 0x60 to 0x98. -/
noncomputable def iKeyRoundP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `KeyRound`: function offsets 0x98 to 0xdc. -/
noncomputable def iKeyRoundP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 3 of `KeyRound`: function offsets 0xdc to 0xec. -/
noncomputable def iKeyRoundP3 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iKeyRoundP1 T.init).getD T.init

end AeadNoLeaksK10Kern.KeyRoundSeg.P1

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iKeyRoundP2 T.init).getD T.init

end AeadNoLeaksK10Kern.KeyRoundSeg.P2

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 12),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 4),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iKeyRoundP3 T.init).getD T.init

end AeadNoLeaksK10Kern.KeyRoundSeg.P3
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainAChain
/-! Generated by `gen.py`: segment `MainA`, function offsets 0x1f8 to 0x32c of
`chacha20_poly1305_open` (text offsets 0x4338 to 0x446c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainA : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea98484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a52#32, 0x6e600a73#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6e2d1d08#32, 0x6e2e1d29#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c0528#32, 0x6f2c5528#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x4ea78463#32, 0x4ea88484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0252#32, 0x4e1a0273#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2e1d08#32, 0x6f270509#32, 0x6f275509#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e092129#32, 0x6e0e41ce#32, 0x6e136273#32, 0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iMainA : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x08#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x08#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x4#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainA`
(function offsets 0x1f8 to 0x32c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainASeg.P<k>` (`iMainAP<k>`, function offsets 0x1f8, 0x310); `MainASeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `MainA`: function offsets 0x1f8 to 0x310. -/
noncomputable def iMainAP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x08#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x08#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `MainA`: function offsets 0x310 to 0x32c. -/
noncomputable def iMainAP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x09#5 0x4#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.MainASeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))),
  (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))),
  (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))))))),
  (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainAP1 T.init).getD T.init

end AeadNoLeaksK10Kern.MainASeg.P1

namespace AeadNoLeaksK10Kern.MainASeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.ext16 (.v 9#5) (.v 9#5) 4),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.ext16 (.v 14#5) (.v 14#5) 8),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.ext16 (.v 19#5) (.v 19#5) 12),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iMainAP2 T.init).getD T.init

end AeadNoLeaksK10Kern.MainASeg.P2
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainBChain
/-! Generated by `gen.py`: segment `MainB`, function offsets 0x394 to 0x4bc of
`chacha20_poly1305_open` (text offsets 0x44d4 to 0x45fc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainB : List (BitVec 32) := [0x4ea68400#32, 0x4ea78421#32, 0x4ea88442#32, 0x4ea58463#32, 0x4ea98484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x6e600a52#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a73#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2a1d08#32, 0x6e2b1ca5#32, 0x6e2e1d29#32, 0x6f2c04d4#32, 0x6f2c54d4#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c04a8#32, 0x6f2c54a8#32, 0x6f2c0525#32, 0x6f2c5525#32, 0x4eb48400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea58484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x4e1a0252#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0273#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1e94#32, 0x6e2d1cc6#32, 0x6e2a1ce7#32, 0x6e2b1d08#32, 0x6e2e1ca5#32, 0x6f2704a9#32, 0x6f2754a9#32, 0x6f270505#32, 0x6f275505#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f270686#32, 0x6f275686#32, 0x6e096129#32, 0x6e0e41ce#32, 0x6e132273#32, 0xf10004e7#32]
noncomputable def iMainB : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x09#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x09#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x08#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x08#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0xc#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainBRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainB`
(function offsets 0x394 to 0x4bc of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainBSeg.P<k>` (`iMainBP<k>`, function offsets 0x394, 0x4ac); `MainBSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `MainB`: function offsets 0x394 to 0x4ac. -/
noncomputable def iMainBP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x09#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x09#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x09#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x08#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x08#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x07#5 0x08#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) :: []

/-- Part 2 of `MainB`: function offsets 0x4ac to 0x4bc. -/
noncomputable def iMainBP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x09#5 0xc#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.MainBSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))))))),
  (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))))))),
  (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))))))),
  (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))))))),
  (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)),
  (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainBP1 T.init).getD T.init

end AeadNoLeaksK10Kern.MainBSeg.P1

namespace AeadNoLeaksK10Kern.MainBSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.ext16 (.v 9#5) (.v 9#5) 12),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.ext16 (.v 14#5) (.v 14#5) 8),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.ext16 (.v 19#5) (.v 19#5) 4),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.sub (.reg 7#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 7#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainBP2 T.init).getD T.init

end AeadNoLeaksK10Kern.MainBSeg.P2
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCmpChain
/-! Generated by `gen.py`: segment `MainCmp`, function offsets 0x110 to 0x114 of
`chacha20_poly1305_open` (text offsets 0x4250 to 0x4254). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainCmp : List (BitVec 32) := [0xf103005f#32]
noncomputable def iMainCmp : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x0c0#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCmpRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainCmp`
(function offsets 0x110 to 0x114 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainCmpSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x0c0#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainCmp T.init).getD T.init

end AeadNoLeaksK10Kern.MainCmpSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCntChain
/-! Generated by `gen.py`: segment `MainCnt`, function offsets 0x15c to 0x170 of
`chacha20_poly1305_open` (text offsets 0x429c to 0x42b0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainCnt : List (BitVec 32) := [0xd344fc44#32, 0xd1002884#32, 0xd2800147#32, 0xeb0400e6#32, 0x9a84d0e7#32]
noncomputable def iMainCnt : List Instr :=
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) 4 63) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x00a#12 false) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x000a#16 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.CondCode.LE)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCntRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainCnt`
(function offsets 0x15c to 0x170 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainCntSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64))),
  (.reg 5#5),
  (.sub (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))),
  (.csel .LE (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.not (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))) (.lit true) (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.lit (((0x000a#16).zeroExtend 64) <<< 0)), (.not (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainCnt T.init).getD T.init

end AeadNoLeaksK10Kern.MainCntSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainFFChain
/-! Generated by `gen.py`: segment `MainFF`, function offsets 0x4c8 to 0x5bc of
`chacha20_poly1305_open` (text offsets 0x4608 to 0x46fc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainFF : List (BitVec 32) := [0x6e341e94#32, 0x6e205a95#32, 0x6eb58735#32, 0x6e1462b4#32, 0x4eb48673#32, 0x4eb985ef#32, 0xd28000ab#32, 0x4e040d74#32, 0x4eb48739#32, 0x4e813814#32, 0x4e817815#32, 0x4e833856#32, 0x4e837857#32, 0x4ed63a80#32, 0x4ed67a81#32, 0x4ed73aa2#32, 0x4ed77aa3#32, 0x4e8638b4#32, 0x4e8678b5#32, 0x4e8838f6#32, 0x4e8878f7#32, 0x4ed63a85#32, 0x4ed67a86#32, 0x4ed73aa7#32, 0x4ed77aa8#32, 0x4e8b3954#32, 0x4e8b7955#32, 0x4e8d3996#32, 0x4e8d7997#32, 0x4ed63a8a#32, 0x4ed67a8b#32, 0x4ed73aac#32, 0x4ed77aad#32, 0x4e9039f4#32, 0x4e9079f5#32, 0x4e923a36#32, 0x4e927a37#32, 0x4ed63a8f#32, 0x4ed67a90#32, 0x4ed73ab1#32, 0x4ed77ab2#32, 0x4eb88400#32, 0x4ebc84a5#32, 0x4ebd854a#32, 0x4ebe85ef#32, 0x4eb88421#32, 0x4ebc84c6#32, 0x4ebd856b#32, 0x4ebe8610#32, 0x4eb88442#32, 0x4ebc84e7#32, 0x4ebd858c#32, 0x4ebe8631#32, 0x4eb88463#32, 0x4ebc8508#32, 0x4ebd85ad#32, 0x4ebe8652#32, 0x4eb88484#32, 0x4ebc8529#32, 0x4ebd85ce#32, 0x4ebe8673#32]
noncomputable def iMainFF : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x05#5 0x14#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x15#5 0x10#5 0x19#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x14#5 0xc#4 0x15#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0b#5) 0x0005#16 0) ::
  (Arm64.Instr.simdInsDup true false 0x04#5 0x1#4 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x01#5 0x3#3 0x00#5 0x14#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x01#5 0x7#3 0x00#5 0x15#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x03#5 0x3#3 0x02#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x03#5 0x7#3 0x02#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x3#3 0x14#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x7#3 0x14#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x3#3 0x15#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x7#3 0x15#5 0x03#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x06#5 0x3#3 0x05#5 0x14#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x06#5 0x7#3 0x05#5 0x15#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x08#5 0x3#3 0x07#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x08#5 0x7#3 0x07#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x3#3 0x14#5 0x05#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x7#3 0x14#5 0x06#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x3#3 0x15#5 0x07#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x7#3 0x15#5 0x08#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x0b#5 0x3#3 0x0a#5 0x14#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x0b#5 0x7#3 0x0a#5 0x15#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x0d#5 0x3#3 0x0c#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x0d#5 0x7#3 0x0c#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x3#3 0x14#5 0x0a#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x7#3 0x14#5 0x0b#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x3#3 0x15#5 0x0c#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x7#3 0x15#5 0x0d#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x10#5 0x3#3 0x0f#5 0x14#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x10#5 0x7#3 0x0f#5 0x15#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x12#5 0x3#3 0x11#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x2#2 0x12#5 0x7#3 0x11#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x3#3 0x14#5 0x0f#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x16#5 0x7#3 0x14#5 0x10#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x3#3 0x15#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x17#5 0x7#3 0x15#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x13#5 0x13#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainFFRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainFF`
(function offsets 0x4c8 to 0x5bc of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainFFSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.zip 64 false (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.v 4#5) (.v 24#5)),
  (.add4s (.zip 64 false (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.v 9#5) (.v 28#5)),
  (.add4s (.zip 64 false (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.v 14#5) (.v 29#5)),
  (.add4s (.zip 64 false (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 true (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 false (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 true (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.add4s (.v 19#5) (.ext16 (.sub4s (.v 25#5) (.not (.lit 0#128))) (.lit 0#128) 12)) (.v 30#5)),
  (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)),
  (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)),
  (.zip 32 false (.v 17#5) (.v 18#5)),
  (.zip 32 true (.v 17#5) (.v 18#5)),
  (.v 24#5),
  (.add4s (.v 25#5) (.dup4s (.lit (((0x0005#16).zeroExtend 64) <<< 0)))),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.lit (((0x0005#16).zeroExtend 64) <<< 0)),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainFF T.init).getD T.init

end AeadNoLeaksK10Kern.MainFFSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainHChain
/-! Generated by `gen.py`: segment `MainH`, function offsets 0x180 to 0x190 of
`chacha20_poly1305_open` (text offsets 0x42c0 to 0x42d0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainH : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iMainH : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainHRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainH`
(function offsets 0x180 to 0x190 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainHSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iMainH T.init).getD T.init

end AeadNoLeaksK10Kern.MainHSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM1Chain
/-! Generated by `gen.py`: segment `MainM1`, function offsets 0x124 to 0x128 of
`chacha20_poly1305_open` (text offsets 0x4264 to 0x4268). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM1 : List (BitVec 32) := [0x4eb81f04#32]
noncomputable def iMainM1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x04#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM1`
(function offsets 0x124 to 0x128 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainM1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 24#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainM1 T.init).getD T.init

end AeadNoLeaksK10Kern.MainM1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM2Chain
/-! Generated by `gen.py`: segment `MainM2`, function offsets 0x12c to 0x130 of
`chacha20_poly1305_open` (text offsets 0x426c to 0x4270). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM2 : List (BitVec 32) := [0x4ebc1f89#32]
noncomputable def iMainM2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x09#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM2`
(function offsets 0x12c to 0x130 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainM2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 28#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainM2 T.init).getD T.init

end AeadNoLeaksK10Kern.MainM2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM3Chain
/-! Generated by `gen.py`: segment `MainM3`, function offsets 0x134 to 0x138 of
`chacha20_poly1305_open` (text offsets 0x4274 to 0x4278). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM3 : List (BitVec 32) := [0x4ebd1fae#32]
noncomputable def iMainM3 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0e#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainM3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM3`
(function offsets 0x134 to 0x138 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainM3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 29#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainM3 T.init).getD T.init

end AeadNoLeaksK10Kern.MainM3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv3Chain
/-! Generated by `gen.py`: segment `MainMv3`, function offsets 0x604 to 0x61c of
`chacha20_poly1305_open` (text offsets 0x4744 to 0x475c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainMv3 : List (BitVec 32) := [0xd1030042#32, 0x4ea31c60#32, 0x4ea81d05#32, 0x4ead1daa#32, 0x4eb21e4f#32, 0xf101005f#32]
noncomputable def iMainMv3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x0c0#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x03#5 0x08#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0d#5 0x03#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x03#5 0x12#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainMv3`
(function offsets 0x604 to 0x61c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainMv3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 3#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 8#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 13#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 18#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x0c0#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.sub (.reg 2#5) (.lit ((0x0c0#12).zeroExtend 64))), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainMv3 T.init).getD T.init

end AeadNoLeaksK10Kern.MainMv3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv4Chain
/-! Generated by `gen.py`: segment `MainMv4`, function offsets 0x638 to 0x650 of
`chacha20_poly1305_open` (text offsets 0x4778 to 0x4790). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainMv4 : List (BitVec 32) := [0xd1010042#32, 0x4ea41c80#32, 0x4ea91d25#32, 0x4eae1dca#32, 0x4eb31e6f#32, 0xf101005f#32]
noncomputable def iMainMv4 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x03#5 0x09#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0e#5 0x03#5 0x0e#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x03#5 0x13#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainMv4`
(function offsets 0x638 to 0x650 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainMv4Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 4#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 9#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 14#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 19#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainMv4 T.init).getD T.init

end AeadNoLeaksK10Kern.MainMv4Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainNopChain
/-! Generated by `gen.py`: segment `MainNop`, function offsets 0x174 to 0x180 of
`chacha20_poly1305_open` (text offsets 0x42b4 to 0x42c0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainNop : List (BitVec 32) := [0xd503201f#32, 0xd503201f#32, 0xd503201f#32]
noncomputable def iMainNop : List Instr :=
  (Arm64.Instr.nop) ::
  (Arm64.Instr.nop) ::
  (Arm64.Instr.nop) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainNopRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainNop`
(function offsets 0x174 to 0x180 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainNopSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainNop T.init).getD T.init

end AeadNoLeaksK10Kern.MainNopSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainStChain
/-! Generated by `gen.py`: segment `MainSt`, function offsets 0x13c to 0x15c of
`chacha20_poly1305_open` (text offsets 0x427c to 0x429c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainSt : List (BitVec 32) := [0xd10080a5#32, 0x4eb985ef#32, 0x4ebe1fd3#32, 0x6e341e94#32, 0x6e205a95#32, 0x6eb58735#32, 0x6e1462b4#32, 0x4eb48673#32]
noncomputable def iMainSt : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x05#5 0x14#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x15#5 0x10#5 0x19#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x14#5 0xc#4 0x15#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x13#5 0x13#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainStRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainSt`
(function offsets 0x13c to 0x15c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainStSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 15#5) (.v 25#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.add4s (.v 30#5) (.ext16 (.sub4s (.v 25#5) (.not (.lit 0#128))) (.lit 0#128) 12)),
  (.ext16 (.sub4s (.v 25#5) (.not (.lit 0#128))) (.lit 0#128) 12),
  (.sub4s (.v 25#5) (.not (.lit 0#128))),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.sub (.reg 5#5) (.lit ((0x020#12).zeroExtend 64))),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainSt T.init).getD T.init

end AeadNoLeaksK10Kern.MainStSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainSubChain
/-! Generated by `gen.py`: segment `MainSub`, function offsets 0x66c to 0x670 of
`chacha20_poly1305_open` (text offsets 0x47ac to 0x47b0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainSub : List (BitVec 32) := [0xd1010042#32]
noncomputable def iMainSub : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainSubRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainSub`
(function offsets 0x66c to 0x670 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainSubSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainSub T.init).getD T.init

end AeadNoLeaksK10Kern.MainSubSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW0Chain
/-! Generated by `gen.py`: segment `MainW0`, function offsets 0x5bc to 0x5d4 of
`chacha20_poly1305_open` (text offsets 0x46fc to 0x4714). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainW0 : List (BitVec 32) := [0x4cdf2034#32, 0x6e201e94#32, 0x6e251eb5#32, 0x6e2a1ed6#32, 0x6e2f1ef7#32, 0x4c9f2014#32]
noncomputable def iMainW0 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0f#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW0`
(function offsets 0x5bc to 0x5d4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainW0Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 0#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 5#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 10#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 15#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 5#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 10#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 15#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainW0 T.init).getD T.init

end AeadNoLeaksK10Kern.MainW0Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW1Chain
/-! Generated by `gen.py`: segment `MainW1`, function offsets 0x5d4 to 0x5ec of
`chacha20_poly1305_open` (text offsets 0x4714 to 0x472c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainW1 : List (BitVec 32) := [0x4cdf2034#32, 0x6e211e94#32, 0x6e261eb5#32, 0x6e2b1ed6#32, 0x6e301ef7#32, 0x4c9f2014#32]
noncomputable def iMainW1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW1`
(function offsets 0x5d4 to 0x5ec of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainW1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 1#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 1#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainW1 T.init).getD T.init

end AeadNoLeaksK10Kern.MainW1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW2Chain
/-! Generated by `gen.py`: segment `MainW2`, function offsets 0x5ec to 0x604 of
`chacha20_poly1305_open` (text offsets 0x472c to 0x4744). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainW2 : List (BitVec 32) := [0x4cdf2034#32, 0x6e221e94#32, 0x6e271eb5#32, 0x6e2c1ed6#32, 0x6e311ef7#32, 0x4c9f2014#32]
noncomputable def iMainW2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW2`
(function offsets 0x5ec to 0x604 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainW2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 2#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 2#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainW2 T.init).getD T.init

end AeadNoLeaksK10Kern.MainW2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW3Chain
/-! Generated by `gen.py`: segment `MainW3`, function offsets 0x620 to 0x638 of
`chacha20_poly1305_open` (text offsets 0x4760 to 0x4778). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainW3 : List (BitVec 32) := [0x4cdf2034#32, 0x6e231e94#32, 0x6e281eb5#32, 0x6e2d1ed6#32, 0x6e321ef7#32, 0x4c9f2014#32]
noncomputable def iMainW3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW3`
(function offsets 0x620 to 0x638 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainW3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 3#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 8#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 13#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 18#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 3#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 8#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 13#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 18#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainW3 T.init).getD T.init

end AeadNoLeaksK10Kern.MainW3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW4Chain
/-! Generated by `gen.py`: segment `MainW4`, function offsets 0x654 to 0x66c of
`chacha20_poly1305_open` (text offsets 0x4794 to 0x47ac). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainW4 : List (BitVec 32) := [0x4cdf2034#32, 0x6e241e94#32, 0x6e291eb5#32, 0x6e2e1ed6#32, 0x6e331ef7#32, 0x4c9f2014#32]
noncomputable def iMainW4 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW4`
(function offsets 0x654 to 0x66c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainW4Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 4#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 9#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 14#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 19#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 4#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 9#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 14#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 19#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iMainW4 T.init).getD T.init

end AeadNoLeaksK10Kern.MainW4Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainX6Chain
/-! Generated by `gen.py`: segment `MainX6`, function offsets 0x4c0 to 0x4c4 of
`chacha20_poly1305_open` (text offsets 0x4600 to 0x4604). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainX6 : List (BitVec 32) := [0xf10004c6#32]
noncomputable def iMainX6 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainX6Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainX6`
(function offsets 0x4c0 to 0x4c4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainX6Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainX6 T.init).getD T.init

end AeadNoLeaksK10Kern.MainX6Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C1Chain
/-! Generated by `gen.py`: segment `O128C1`, function offsets 0x1168 to 0x1180 of
`chacha20_poly1305_open` (text offsets 0x52a8 to 0x52c0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128C1 : List (BitVec 32) := [0x4cdf2034#32, 0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iO128C1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x14#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128C1`
(function offsets 0x1168 to 0x1180 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128C1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.q .init (.reg 1#5)),
  (.q .init (.add (.reg 1#5) 16#64)),
  (.q .init (.add (.reg 1#5) 32#64)),
  (.q .init (.add (.reg 1#5) 48#64)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.q .init (.reg 1#5))) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.q .init (.reg 1#5))) (.carry (.reg 8#5) (.lane 64 0 (.q .init (.reg 1#5))) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.q .init (.reg 1#5))) (.carry (.reg 8#5) (.lane 64 0 (.q .init (.reg 1#5))) (.lit false)))),
  (.lane 64 0 (.q .init (.reg 1#5))),
  (.lane 64 1 (.q .init (.reg 1#5))),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.q .init (.reg 1#5))), (.carry (.reg 8#5) (.lane 64 0 (.q .init (.reg 1#5))) (.lit false)))

noncomputable def sym : T.SSt := (T.run iO128C1 T.init).getD T.init

end AeadNoLeaksK10Kern.O128C1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C2Chain
/-! Generated by `gen.py`: segment `O128C2`, function offsets 0x11e8 to 0x11fc of
`chacha20_poly1305_open` (text offsets 0x5328 to 0x533c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128C2 : List (BitVec 32) := [0x4e083eab#32, 0x4e183eac#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iO128C2 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x15#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x15#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128C2`
(function offsets 0x11e8 to 0x11fc of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128C2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.v 21#5)) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.v 21#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 21#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 21#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 21#5)) (.lit false)))),
  (.lane 64 0 (.v 21#5)),
  (.lane 64 1 (.v 21#5)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.v 21#5)), (.carry (.reg 8#5) (.lane 64 0 (.v 21#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iO128C2 T.init).getD T.init

end AeadNoLeaksK10Kern.O128C2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C3Chain
/-! Generated by `gen.py`: segment `O128C3`, function offsets 0x1264 to 0x1278 of
`chacha20_poly1305_open` (text offsets 0x53a4 to 0x53b8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128C3 : List (BitVec 32) := [0x4e083ecb#32, 0x4e183ecc#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iO128C3 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x16#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x16#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128C3`
(function offsets 0x1264 to 0x1278 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128C3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.v 22#5)) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.v 22#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 22#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 22#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 22#5)) (.lit false)))),
  (.lane 64 0 (.v 22#5)),
  (.lane 64 1 (.v 22#5)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.v 22#5)), (.carry (.reg 8#5) (.lane 64 0 (.v 22#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iO128C3 T.init).getD T.init

end AeadNoLeaksK10Kern.O128C3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C4Chain
/-! Generated by `gen.py`: segment `O128C4`, function offsets 0x12e0 to 0x12f4 of
`chacha20_poly1305_open` (text offsets 0x5420 to 0x5434). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128C4 : List (BitVec 32) := [0x4e083eeb#32, 0x4e183eec#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iO128C4 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x17#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x17#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128C4`
(function offsets 0x12e0 to 0x12f4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128C4Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.v 23#5)) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.v 23#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 23#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 23#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 23#5)) (.lit false)))),
  (.lane 64 0 (.v 23#5)),
  (.lane 64 1 (.v 23#5)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.v 23#5)), (.carry (.reg 8#5) (.lane 64 0 (.v 23#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iO128C4 T.init).getD T.init

end AeadNoLeaksK10Kern.O128C4Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C5Chain
/-! Generated by `gen.py`: segment `O128C5`, function offsets 0x135c to 0x1384 of
`chacha20_poly1305_open` (text offsets 0x549c to 0x54c4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128C5 : List (BitVec 32) := [0x6e201e94#32, 0x6e251eb5#32, 0x6e2a1ed6#32, 0x6e2f1ef7#32, 0x4c9f2014#32, 0xd1010042#32, 0x4ea11c20#32, 0x4ea61cc5#32, 0x4eab1d6a#32, 0x4eb01e0f#32]
noncomputable def iO128C5 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0f#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0b#5 0x03#5 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x03#5 0x10#5 0x0f#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128C5Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128C5`
(function offsets 0x135c to 0x1384 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128C5Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 1#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 6#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 11#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 16#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.v 20#5) (.v 0#5)),
  (.xor (.v 21#5) (.v 5#5)),
  (.xor (.v 22#5) (.v 10#5)),
  (.xor (.v 23#5) (.v 15#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.v 20#5) (.v 0#5))) (.add (.reg 0#5) 16#64) (.xor (.v 21#5) (.v 5#5))) (.add (.reg 0#5) 32#64) (.xor (.v 22#5) (.v 10#5))) (.add (.reg 0#5) 48#64) (.xor (.v 23#5) (.v 15#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128C5 T.init).getD T.init

end AeadNoLeaksK10Kern.O128C5Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128FChain
/-! Generated by `gen.py`: segment `O128F`, function offsets 0x111c to 0x115c of
`chacha20_poly1305_open` (text offsets 0x525c to 0x529c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128F : List (BitVec 32) := [0x4eb88400#32, 0x4eb88421#32, 0x4eb88442#32, 0x4ebc84a5#32, 0x4ebc84c6#32, 0x4ebc84e7#32, 0x4ebd854a#32, 0x4ebd856b#32, 0x4eb987de#32, 0x4ebe85ef#32, 0x4eb987de#32, 0x4ebe8610#32, 0x4e3b1c42#32, 0x4e083c50#32, 0x4e183c51#32, 0x4ea71cfb#32]
noncomputable def iO128F : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x1b#5 0x03#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x03#5 0x07#5 0x1b#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128F`
(function offsets 0x111c to 0x115c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128FSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.v 0#5) (.v 24#5)),
  (.add4s (.v 1#5) (.v 24#5)),
  (.and (.add4s (.v 2#5) (.v 24#5)) (.v 27#5)),
  (.v 3#5),
  (.v 4#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.add4s (.v 6#5) (.v 28#5)),
  (.add4s (.v 7#5) (.v 28#5)),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.v 10#5) (.v 29#5)),
  (.add4s (.v 11#5) (.v 29#5)),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 15#5) (.add4s (.v 30#5) (.v 25#5))),
  (.add4s (.v 16#5) (.add4s (.add4s (.v 30#5) (.v 25#5)) (.v 25#5))),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.add4s (.v 7#5) (.v 28#5)),
  (.v 28#5),
  (.v 29#5),
  (.add4s (.add4s (.v 30#5) (.v 25#5)) (.v 25#5)),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.lane 64 0 (.and (.add4s (.v 2#5) (.v 24#5)) (.v 27#5))),
  (.lane 64 1 (.and (.add4s (.v 2#5) (.v 24#5)) (.v 27#5))),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128F T.init).getD T.init

end AeadNoLeaksK10Kern.O128FSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H0Chain
/-! Generated by `gen.py`: segment `O128H0`, function offsets 0x1384 to 0x138c of
`chacha20_poly1305_open` (text offsets 0x54c4 to 0x54cc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128H0 : List (BitVec 32) := [0xd344fc44#32, 0xaa0103e3#32]
noncomputable def iO128H0 : List Instr :=
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) 4 63) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128H0`
(function offsets 0x1384 to 0x138c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128H0Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 1#5),
  (.lsr (.reg 2#5) 4),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128H0 T.init).getD T.init

end AeadNoLeaksK10Kern.O128H0Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H1Chain
/-! Generated by `gen.py`: segment `O128H1`, function offsets 0x1390 to 0x13a0 of
`chacha20_poly1305_open` (text offsets 0x54d0 to 0x54e0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128H1 : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iO128H1 : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128H1`
(function offsets 0x1390 to 0x13a0 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128H1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iO128H1 T.init).getD T.init

end AeadNoLeaksK10Kern.O128H1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H2Chain
/-! Generated by `gen.py`: segment `O128H2`, function offsets 0x1408 to 0x140c of
`chacha20_poly1305_open` (text offsets 0x5548 to 0x554c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128H2 : List (BitVec 32) := [0xd1000484#32]
noncomputable def iO128H2 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128H2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128H2`
(function offsets 0x1408 to 0x140c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128H2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.reg 4#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128H2 T.init).getD T.init

end AeadNoLeaksK10Kern.O128H2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128RChain
/-! Generated by `gen.py`: segment `O128R`, function offsets 0xf7c to 0x1118 of
`chacha20_poly1305_open` (text offsets 0x50bc to 0x5258). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128R : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0620c6#32, 0x6e0720e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f61ef#32, 0x6e106210#32, 0x6e116231#32, 0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0660c6#32, 0x6e0760e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f21ef#32, 0x6e102210#32, 0x6e112231#32, 0xf10004c6#32]
noncomputable def iO128R : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128R`
(function offsets 0xf7c to 0x1118 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `O128RSeg.P<k>` (`iO128RP<k>`, function offsets 0xf7c, 0x1024, 0x10f0); `O128RSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `O128R`: function offsets 0xf7c to 0x1024. -/
noncomputable def iO128RP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `O128R`: function offsets 0x1024 to 0x10f0. -/
noncomputable def iO128RP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 3 of `O128R`: function offsets 0x10f0 to 0x1118. -/
noncomputable def iO128RP3 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.O128RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))),
  (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128RP1 T.init).getD T.init

end AeadNoLeaksK10Kern.O128RSeg.P1

namespace AeadNoLeaksK10Kern.O128RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))),
  (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))))))),
  (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))))))),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))))),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))),
  (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5))),
  (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5))),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128RP2 T.init).getD T.init

end AeadNoLeaksK10Kern.O128RSeg.P2

namespace AeadNoLeaksK10Kern.O128RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 12),
  (.ext16 (.v 6#5) (.v 6#5) 12),
  (.ext16 (.v 7#5) (.v 7#5) 12),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.ext16 (.v 11#5) (.v 11#5) 8),
  (.ext16 (.v 12#5) (.v 12#5) 8),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 4),
  (.ext16 (.v 16#5) (.v 16#5) 4),
  (.ext16 (.v 17#5) (.v 17#5) 4),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iO128RP3 T.init).getD T.init

end AeadNoLeaksK10Kern.O128RSeg.P3
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128SChain
/-! Generated by `gen.py`: segment `O128S`, function offsets 0xf3c to 0xf7c of
`chacha20_poly1305_open` (text offsets 0x507c to 0x50bc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128S : List (BitVec 32) := [0x6e391f39#32, 0xd280002b#32, 0x4e041d79#32, 0x4eb81f00#32, 0x4eb81f01#32, 0x4eb81f02#32, 0x4ebc1f85#32, 0x4ebc1f86#32, 0x4ebc1f87#32, 0x4ebd1faa#32, 0x4ebd1fab#32, 0x4ebd1fac#32, 0x4ebe1fd1#32, 0x4eb9862f#32, 0x4eb985f0#32, 0xd2800146#32]
noncomputable def iO128S : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x19#5 0x19#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0b#5) 0x0001#16 0) ::
  (Arm64.Instr.simdInsDup true false 0x04#5 0x3#4 0x0b#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x11#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x10#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x000a#16 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128SRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128S`
(function offsets 0xf3c to 0xf7c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128SSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 24#5),
  (.v 24#5),
  (.v 24#5),
  (.v 3#5),
  (.v 4#5),
  (.v 28#5),
  (.v 28#5),
  (.v 28#5),
  (.v 8#5),
  (.v 9#5),
  (.v 29#5),
  (.v 29#5),
  (.v 29#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 30#5) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))),
  (.add4s (.add4s (.v 30#5) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))),
  (.v 30#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128)),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.lit (((0x000a#16).zeroExtend 64) <<< 0)),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.lit (((0x0001#16).zeroExtend 64) <<< 0)),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iO128S T.init).getD T.init

end AeadNoLeaksK10Kern.O128SSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128TChain
/-! Generated by `gen.py`: segment `O128T`, function offsets 0x1160 to 0x1164 of
`chacha20_poly1305_open` (text offsets 0x52a0 to 0x52a4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wO128T : List (BitVec 32) := [0xf101005f#32]
noncomputable def iO128T : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.O128TRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `O128T`
(function offsets 0x1160 to 0x1164 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.O128TSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iO128T T.init).getD T.init

end AeadNoLeaksK10Kern.O128TSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.SetupChain
/-! Generated by `gen.py`: segment `Setup`, function offsets 0x20 to 0x44 of
`chacha20_poly1305_open` (text offsets 0x4160 to 0x4184). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wSetup : List (BitVec 32) := [0x4c402178#32, 0x4c4060bc#32, 0xd280002f#32, 0xd2800008#32, 0xd2800009#32, 0xd280000a#32, 0x4e081c9f#32, 0x4e181c5f#32, 0xf102005f#32]
noncomputable def iSetup : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x0b#5) false 0x00#5 0x18#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 3 (Arm64.Reg.gpr 0x05#5) false 0x00#5 0x1c#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x08#5) 0x0000#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x09#5) 0x0000#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0000#16 0) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x04#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x02#5 0x1f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x080#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.SetupRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Setup`
(function offsets 0x20 to 0x44 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.SetupSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.q .init (.reg 11#5)),
  (.q .init (.add (.reg 11#5) 16#64)),
  (.q .init (.add (.reg 11#5) 32#64)),
  (.q .init (.add (.reg 11#5) 48#64)),
  (.q .init (.reg 5#5)),
  (.q .init (.add (.reg 5#5) 16#64)),
  (.q .init (.add (.reg 5#5) 32#64)),
  (.insX 64 1 (.reg 2#5) (.insX 64 0 (.reg 4#5) (.v 31#5)))]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.lit (((0x0000#16).zeroExtend 64) <<< 0)),
  (.lit (((0x0000#16).zeroExtend 64) <<< 0)),
  (.lit (((0x0000#16).zeroExtend 64) <<< 0)),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.lit (((0x0001#16).zeroExtend 64) <<< 0)),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x080#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iSetup T.init).getD T.init

end AeadNoLeaksK10Kern.SetupSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128DChain
/-! Generated by `gen.py`: segment `T128D`, function offsets 0xb6c to 0xb70 of
`chacha20_poly1305_open` (text offsets 0x4cac to 0x4cb0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128D : List (BitVec 32) := [0xf1000484#32]
noncomputable def iT128D : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128DRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128D`
(function offsets 0xb6c to 0xb70 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128DSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.reg 4#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 4#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT128D T.init).getD T.init

end AeadNoLeaksK10Kern.T128DSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128EChain
/-! Generated by `gen.py`: segment `T128E`, function offsets 0xc2c to 0xc30 of
`chacha20_poly1305_open` (text offsets 0x4d6c to 0x4d70). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128E : List (BitVec 32) := [0xd1010042#32]
noncomputable def iT128E : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128E`
(function offsets 0xc2c to 0xc30 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128ESeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128E T.init).getD T.init

end AeadNoLeaksK10Kern.T128ESeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128FChain
/-! Generated by `gen.py`: segment `T128F`, function offsets 0xbec to 0xc14 of
`chacha20_poly1305_open` (text offsets 0x4d2c to 0x4d54). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128F : List (BitVec 32) := [0x4eb88400#32, 0x4eb88421#32, 0x4ebc84a5#32, 0x4ebc84c6#32, 0x4ebd854a#32, 0x4ebd856b#32, 0x4ebe85ef#32, 0x4ebe8610#32, 0x4eb685ef#32, 0x4eb78610#32]
noncomputable def iT128F : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x10#5 0x10#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128F`
(function offsets 0xbec to 0xc14 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128FSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.v 0#5) (.v 24#5)),
  (.add4s (.v 1#5) (.v 24#5)),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.add4s (.v 6#5) (.v 28#5)),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.v 10#5) (.v 29#5)),
  (.add4s (.v 11#5) (.v 29#5)),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.add4s (.v 15#5) (.v 30#5)) (.v 22#5)),
  (.add4s (.add4s (.v 16#5) (.v 30#5)) (.v 23#5)),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128F T.init).getD T.init

end AeadNoLeaksK10Kern.T128FSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128HChain
/-! Generated by `gen.py`: segment `T128H`, function offsets 0xb70 to 0xb80 of
`chacha20_poly1305_open` (text offsets 0x4cb0 to 0x4cc0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128H : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT128H : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128HRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128H`
(function offsets 0xb70 to 0xb80 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128HSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT128H T.init).getD T.init

end AeadNoLeaksK10Kern.T128HSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128RChain
/-! Generated by `gen.py`: segment `T128R`, function offsets 0xa50 to 0xb64 of
`chacha20_poly1305_open` (text offsets 0x4b90 to 0x4ca4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128R : List (BitVec 32) := [0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0a414a#32, 0x6e0f61ef#32, 0x4ea68421#32, 0x6e211e10#32, 0x6e600a10#32, 0x4eb0856b#32, 0x6e2b1cc6#32, 0x6f2c04d4#32, 0x6f2c54d4#32, 0x4eb48421#32, 0x6e211e10#32, 0x4e1a0210#32, 0x4eb0856b#32, 0x6e2b1e94#32, 0x6f270686#32, 0x6f275686#32, 0x6e0620c6#32, 0x6e0b416b#32, 0x6e106210#32, 0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0a414a#32, 0x6e0f21ef#32, 0x4ea68421#32, 0x6e211e10#32, 0x6e600a10#32, 0x4eb0856b#32, 0x6e2b1cc6#32, 0x6f2c04d4#32, 0x6f2c54d4#32, 0x4eb48421#32, 0x6e211e10#32, 0x4e1a0210#32, 0x4eb0856b#32, 0x6e2b1e94#32, 0x6f270686#32, 0x6f275686#32, 0x6e0660c6#32, 0x6e0b416b#32, 0x6e102210#32, 0xf10004c6#32]
noncomputable def iT128R : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128R`
(function offsets 0xa50 to 0xb64 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 5 parts `T128RSeg.P<k>` (`iT128RP<k>`, function offsets 0xa50, 0xa88, 0xacc, 0xb10, 0xb54); `T128RSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `T128R`: function offsets 0xa50 to 0xa88. -/
noncomputable def iT128RP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `T128R`: function offsets 0xa88 to 0xacc. -/
noncomputable def iT128RP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) :: []

/-- Part 3 of `T128R`: function offsets 0xacc to 0xb10. -/
noncomputable def iT128RP3 : List Instr :=
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 4 of `T128R`: function offsets 0xb10 to 0xb54. -/
noncomputable def iT128RP4 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x06#5) :: []

/-- Part 5 of `T128R`: function offsets 0xb54 to 0xb64. -/
noncomputable def iT128RP5 : List Instr :=
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.T128RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128RP1 T.init).getD T.init

end AeadNoLeaksK10Kern.T128RSeg.P1

namespace AeadNoLeaksK10Kern.T128RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 4),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 12),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128RP2 T.init).getD T.init

end AeadNoLeaksK10Kern.T128RSeg.P2

namespace AeadNoLeaksK10Kern.T128RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.ext16 (.v 6#5) (.v 6#5) 4),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.ext16 (.v 11#5) (.v 11#5) 8),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.ext16 (.v 16#5) (.v 16#5) 12),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128RP3 T.init).getD T.init

end AeadNoLeaksK10Kern.T128RSeg.P3

namespace AeadNoLeaksK10Kern.T128RSeg.P4
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 12),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 4),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128RP4 T.init).getD T.init

end AeadNoLeaksK10Kern.T128RSeg.P4

namespace AeadNoLeaksK10Kern.T128RSeg.P5
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.ext16 (.v 6#5) (.v 6#5) 12),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.ext16 (.v 11#5) (.v 11#5) 8),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.ext16 (.v 16#5) (.v 16#5) 4),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT128RP5 T.init).getD T.init

end AeadNoLeaksK10Kern.T128RSeg.P5
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128SChain
/-! Generated by `gen.py`: segment `T128S`, function offsets 0xa0c to 0xa50 of
`chacha20_poly1305_open` (text offsets 0x4b4c to 0x4b90). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128S : List (BitVec 32) := [0x4eb81f00#32, 0x4eb81f01#32, 0x4ebc1f85#32, 0x4ebc1f86#32, 0x4ebd1faa#32, 0x4ebd1fab#32, 0x4ebe1fcf#32, 0x4ebe1fd0#32, 0x6e371ef7#32, 0x6e361ed6#32, 0x6e040737#32, 0x4e081df6#32, 0x4eb786d6#32, 0x4eb685ef#32, 0x4eb78610#32, 0xd2800146#32, 0xcb0400c6#32]
noncomputable def iT128S : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true true 0x04#5 0x0#4 0x19#5 0x17#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0f#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x000a#16 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128SRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128S`
(function offsets 0xa0c to 0xa50 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128SSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 24#5),
  (.v 24#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 28#5),
  (.v 28#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 29#5),
  (.v 29#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 30#5) (.add4s (.insX 64 0 (.reg 15#5) (.lit 0#128)) (.insE 32 0 0 (.v 25#5) (.lit 0#128)))),
  (.add4s (.v 30#5) (.insE 32 0 0 (.v 25#5) (.lit 0#128))),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.add4s (.insX 64 0 (.reg 15#5) (.lit 0#128)) (.insE 32 0 0 (.v 25#5) (.lit 0#128))),
  (.insE 32 0 0 (.v 25#5) (.lit 0#128)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.reg 4#5)),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128S T.init).getD T.init

end AeadNoLeaksK10Kern.T128SSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128WChain
/-! Generated by `gen.py`: segment `T128W`, function offsets 0xc14 to 0xc2c of
`chacha20_poly1305_open` (text offsets 0x4d54 to 0x4d6c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT128W : List (BitVec 32) := [0x4cdf2034#32, 0x6e211e94#32, 0x6e261eb5#32, 0x6e2b1ed6#32, 0x6e301ef7#32, 0x4c9f2014#32]
noncomputable def iT128W : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T128WRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T128W`
(function offsets 0xc14 to 0xc2c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T128WSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 1#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 1#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT128W T.init).getD T.init

end AeadNoLeaksK10Kern.T128WSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16AChain
/-! Generated by `gen.py`: segment `T16A`, function offsets 0xdac to 0xdc0 of
`chacha20_poly1305_open` (text offsets 0x4eec to 0x4f00). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT16A : List (BitVec 32) := [0x6e341e94#32, 0x6e351eb5#32, 0x6e205a96#32, 0x8b020027#32, 0xaa0203e6#32]
noncomputable def iT16A : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x05#5 0x14#5 0x16#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16ARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T16A`
(function offsets 0xdac to 0xdc0 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T16ASeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.lit 0#128),
  (.lit 0#128),
  (.not (.lit 0#128)),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 2#5),
  (.addr (.reg 1#5) (.reg 2#5)),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT16A T.init).getD T.init

end AeadNoLeaksK10Kern.T16ASeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16BChain
/-! Generated by `gen.py`: segment `T16B`, function offsets 0xdc0 to 0xdd4 of
`chacha20_poly1305_open` (text offsets 0x4f00 to 0x4f14). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT16B : List (BitVec 32) := [0x6e147a94#32, 0x385ffceb#32, 0x4e011d74#32, 0x6e157ad5#32, 0xf1000442#32]
noncomputable def iT16B : List Instr :=
  (Arm64.Instr.simdExt true 0x14#5 0xf#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.gpr 0x07#5) 0xffffffffffffffff#64)) ::
  (Arm64.Instr.simdInsDup true false 0x01#5 0x3#4 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x15#5 0xf#4 0x16#5 0x15#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16BRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T16B`
(function offsets 0xdc0 to 0xdd4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T16BSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.insX 8 0 (.ldb .init (.add (.reg 7#5) 0xffffffffffffffff#64)) (.ext16 (.v 20#5) (.v 20#5) 15)),
  (.ext16 (.v 22#5) (.v 21#5) 15),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.add (.reg 7#5) 0xffffffffffffffff#64),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.ldb .init (.add (.reg 7#5) 0xffffffffffffffff#64)),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT16B T.init).getD T.init

end AeadNoLeaksK10Kern.T16BSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16CChain
/-! Generated by `gen.py`: segment `T16C`, function offsets 0xdd8 to 0xdf0 of
`chacha20_poly1305_open` (text offsets 0x4f18 to 0x4f30). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT16C : List (BitVec 32) := [0x4e351e94#32, 0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT16C : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x15#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x14#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16CRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T16C`
(function offsets 0xdd8 to 0xdf0 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T16CSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.and (.v 20#5) (.v 21#5)),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.and (.v 20#5) (.v 21#5))) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.and (.v 20#5) (.v 21#5))) (.carry (.reg 8#5) (.lane 64 0 (.and (.v 20#5) (.v 21#5))) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.and (.v 20#5) (.v 21#5))) (.carry (.reg 8#5) (.lane 64 0 (.and (.v 20#5) (.v 21#5))) (.lit false)))),
  (.lane 64 0 (.and (.v 20#5) (.v 21#5))),
  (.lane 64 1 (.and (.v 20#5) (.v 21#5))),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.and (.v 20#5) (.v 21#5))), (.carry (.reg 8#5) (.lane 64 0 (.and (.v 20#5) (.v 21#5))) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT16C T.init).getD T.init

end AeadNoLeaksK10Kern.T16CSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16DChain
/-! Generated by `gen.py`: segment `T16D`, function offsets 0xe58 to 0xe5c of
`chacha20_poly1305_open` (text offsets 0x4f98 to 0x4f9c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT16D : List (BitVec 32) := [0x6e201e94#32]
noncomputable def iT16D : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16DRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T16D`
(function offsets 0xe58 to 0xe5c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T16DSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.v 20#5) (.v 0#5)),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT16D T.init).getD T.init

end AeadNoLeaksK10Kern.T16DSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16EChain
/-! Generated by `gen.py`: segment `T16E`, function offsets 0xe5c to 0xe6c of
`chacha20_poly1305_open` (text offsets 0x4f9c to 0x4fac). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT16E : List (BitVec 32) := [0xe013e8b#32, 0x3800140b#32, 0x6e140a94#32, 0xf10004c6#32]
noncomputable def iT16E : List Instr :=
  (Arm64.Instr.simdInsDup false false 0x01#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000001#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x1#4 0x14#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T16ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T16E`
(function offsets 0xe5c to 0xe6c of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T16ESeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.ext16 (.v 20#5) (.v 20#5) 1),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 0x0000000000000001#64),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.lanew 8 0 (.v 20#5)),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w8 .init (.reg 0#5) (.lanew 8 0 (.v 20#5)))
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT16E T.init).getD T.init

end AeadNoLeaksK10Kern.T16ESeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192DChain
/-! Generated by `gen.py`: segment `T192D`, function offsets 0x990 to 0x994 of
`chacha20_poly1305_open` (text offsets 0x4ad0 to 0x4ad4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192D : List (BitVec 32) := [0xd1000484#32]
noncomputable def iT192D : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192DRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192D`
(function offsets 0x990 to 0x994 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192DSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.reg 4#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192D T.init).getD T.init

end AeadNoLeaksK10Kern.T192DSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192EChain
/-! Generated by `gen.py`: segment `T192E`, function offsets 0xa04 to 0xa08 of
`chacha20_poly1305_open` (text offsets 0x4b44 to 0x4b48). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192E : List (BitVec 32) := [0xd1020042#32]
noncomputable def iT192E : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x080#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192E`
(function offsets 0xa04 to 0xa08 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192ESeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.sub (.reg 2#5) (.lit ((0x080#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192E T.init).getD T.init

end AeadNoLeaksK10Kern.T192ESeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192FChain
/-! Generated by `gen.py`: segment `T192F`, function offsets 0x998 to 0x9d4 of
`chacha20_poly1305_open` (text offsets 0x4ad8 to 0x4b14). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192F : List (BitVec 32) := [0x4eb88400#32, 0x4eb88421#32, 0x4eb88442#32, 0x4ebc84a5#32, 0x4ebc84c6#32, 0x4ebc84e7#32, 0x4ebd854a#32, 0x4ebd856b#32, 0x4ebd858c#32, 0x4ebe85ef#32, 0x4ebe8610#32, 0x4ebe8631#32, 0x4eb585ef#32, 0x4eb78610#32, 0x4eb68631#32]
noncomputable def iT192F : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x10#5 0x11#5 0x11#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192F`
(function offsets 0x998 to 0x9d4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192FSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.v 0#5) (.v 24#5)),
  (.add4s (.v 1#5) (.v 24#5)),
  (.add4s (.v 2#5) (.v 24#5)),
  (.v 3#5),
  (.v 4#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.add4s (.v 6#5) (.v 28#5)),
  (.add4s (.v 7#5) (.v 28#5)),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.v 10#5) (.v 29#5)),
  (.add4s (.v 11#5) (.v 29#5)),
  (.add4s (.v 12#5) (.v 29#5)),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.add4s (.v 15#5) (.v 30#5)) (.v 21#5)),
  (.add4s (.add4s (.v 16#5) (.v 30#5)) (.v 23#5)),
  (.add4s (.add4s (.v 17#5) (.v 30#5)) (.v 22#5)),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192F T.init).getD T.init

end AeadNoLeaksK10Kern.T192FSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192H2Chain
/-! Generated by `gen.py`: segment `T192H2`, function offsets 0x918 to 0x928 of
`chacha20_poly1305_open` (text offsets 0x4a58 to 0x4a68). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192H2 : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT192H2 : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192H2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192H2`
(function offsets 0x918 to 0x928 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192H2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT192H2 T.init).getD T.init

end AeadNoLeaksK10Kern.T192H2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192HChain
/-! Generated by `gen.py`: segment `T192H`, function offsets 0x6f4 to 0x704 of
`chacha20_poly1305_open` (text offsets 0x4834 to 0x4844). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192H : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT192H : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192HRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192H`
(function offsets 0x6f4 to 0x704 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192HSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT192H T.init).getD T.init

end AeadNoLeaksK10Kern.T192HSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192RChain
/-! Generated by `gen.py`: segment `T192R`, function offsets 0x76c to 0x908 of
`chacha20_poly1305_open` (text offsets 0x48ac to 0x4a48). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192R : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0620c6#32, 0x6e0720e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f61ef#32, 0x6e106210#32, 0x6e116231#32, 0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0660c6#32, 0x6e0760e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f21ef#32, 0x6e102210#32, 0x6e112231#32, 0xf10004e7#32]
noncomputable def iT192R : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192R`
(function offsets 0x76c to 0x908 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `T192RSeg.P<k>` (`iT192RP<k>`, function offsets 0x76c, 0x814, 0x8e0); `T192RSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `T192R`: function offsets 0x76c to 0x814. -/
noncomputable def iT192RP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `T192R`: function offsets 0x814 to 0x8e0. -/
noncomputable def iT192RP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0x4#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0xc#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x10#5 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x10#5 0x10#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x10#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 3 of `T192R`: function offsets 0x8e0 to 0x908. -/
noncomputable def iT192RP3 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x06#5 0xc#4 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdExt true 0x10#5 0x4#4 0x10#5 0x10#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.T192RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))),
  (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))),
  (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192RP1 T.init).getD T.init

end AeadNoLeaksK10Kern.T192RSeg.P1

namespace AeadNoLeaksK10Kern.T192RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))),
  (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))))))),
  (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))))))),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))))),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))))),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))),
  (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5))),
  (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5))),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192RP2 T.init).getD T.init

end AeadNoLeaksK10Kern.T192RSeg.P2

namespace AeadNoLeaksK10Kern.T192RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 12),
  (.ext16 (.v 6#5) (.v 6#5) 12),
  (.ext16 (.v 7#5) (.v 7#5) 12),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.ext16 (.v 11#5) (.v 11#5) 8),
  (.ext16 (.v 12#5) (.v 12#5) 8),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 4),
  (.ext16 (.v 16#5) (.v 16#5) 4),
  (.ext16 (.v 17#5) (.v 17#5) 4),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.sub (.reg 7#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 7#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT192RP3 T.init).getD T.init

end AeadNoLeaksK10Kern.T192RSeg.P3
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192SChain
/-! Generated by `gen.py`: segment `T192S`, function offsets 0x68c to 0x6f0 of
`chacha20_poly1305_open` (text offsets 0x47cc to 0x4830). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192S : List (BitVec 32) := [0x4eb81f00#32, 0x4eb81f01#32, 0x4eb81f02#32, 0x4ebc1f85#32, 0x4ebc1f86#32, 0x4ebc1f87#32, 0x4ebd1faa#32, 0x4ebd1fab#32, 0x4ebd1fac#32, 0x4ebe1fcf#32, 0x4ebe1fd0#32, 0x4ebe1fd1#32, 0x6e371ef7#32, 0x6e351eb5#32, 0x6e040737#32, 0x4e081df5#32, 0x4eb586f6#32, 0x4eb586d5#32, 0x4eb585ef#32, 0x4eb78610#32, 0x4eb68631#32, 0xd2800147#32, 0xeb0400e6#32, 0x9a84d0e7#32, 0xcb070084#32]
noncomputable def iT192S : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdInsDup true true 0x04#5 0x0#4 0x19#5 0x17#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0f#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x17#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x16#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x10#5 0x11#5 0x11#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x000a#16 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.CondCode.LE)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192SRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192S`
(function offsets 0x68c to 0x6f0 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192SSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 24#5),
  (.v 24#5),
  (.v 24#5),
  (.v 3#5),
  (.v 4#5),
  (.v 28#5),
  (.v 28#5),
  (.v 28#5),
  (.v 8#5),
  (.v 9#5),
  (.v 29#5),
  (.v 29#5),
  (.v 29#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 30#5) (.add4s (.add4s (.insE 32 0 0 (.v 25#5) (.lit 0#128)) (.insX 64 0 (.reg 15#5) (.lit 0#128))) (.insX 64 0 (.reg 15#5) (.lit 0#128)))),
  (.add4s (.v 30#5) (.insE 32 0 0 (.v 25#5) (.lit 0#128))),
  (.add4s (.v 30#5) (.add4s (.insE 32 0 0 (.v 25#5) (.lit 0#128)) (.insX 64 0 (.reg 15#5) (.lit 0#128)))),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.add4s (.add4s (.insE 32 0 0 (.v 25#5) (.lit 0#128)) (.insX 64 0 (.reg 15#5) (.lit 0#128))) (.insX 64 0 (.reg 15#5) (.lit 0#128))),
  (.add4s (.insE 32 0 0 (.v 25#5) (.lit 0#128)) (.insX 64 0 (.reg 15#5) (.lit 0#128))),
  (.insE 32 0 0 (.v 25#5) (.lit 0#128)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.reg 4#5) (.csel .LE (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.not (.reg 4#5)) (.lit true) (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.reg 4#5))),
  (.reg 5#5),
  (.sub (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.reg 4#5)),
  (.csel .LE (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.not (.reg 4#5)) (.lit true) (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.reg 4#5)),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.lit (((0x000a#16).zeroExtend 64) <<< 0)), (.not (.reg 4#5)), (.lit true))

noncomputable def sym : T.SSt := (T.run iT192S T.init).getD T.init

end AeadNoLeaksK10Kern.T192SSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192W1Chain
/-! Generated by `gen.py`: segment `T192W1`, function offsets 0x9d4 to 0x9ec of
`chacha20_poly1305_open` (text offsets 0x4b14 to 0x4b2c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192W1 : List (BitVec 32) := [0x4cdf2034#32, 0x6e211e94#32, 0x6e261eb5#32, 0x6e2b1ed6#32, 0x6e301ef7#32, 0x4c9f2014#32]
noncomputable def iT192W1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192W1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192W1`
(function offsets 0x9d4 to 0x9ec of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192W1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 1#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 1#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192W1 T.init).getD T.init

end AeadNoLeaksK10Kern.T192W1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192W2Chain
/-! Generated by `gen.py`: segment `T192W2`, function offsets 0x9ec to 0xa04 of
`chacha20_poly1305_open` (text offsets 0x4b2c to 0x4b44). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192W2 : List (BitVec 32) := [0x4cdf2034#32, 0x6e221e94#32, 0x6e271eb5#32, 0x6e2c1ed6#32, 0x6e311ef7#32, 0x4c9f2014#32]
noncomputable def iT192W2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192W2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192W2`
(function offsets 0x9ec to 0xa04 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192W2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 2#5)),
  (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5)),
  (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5)),
  (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 64#64),
  (.add (.reg 1#5) 64#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 2#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT192W2 T.init).getD T.init

end AeadNoLeaksK10Kern.T192W2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192X6Chain
/-! Generated by `gen.py`: segment `T192X6`, function offsets 0x90c to 0x910 of
`chacha20_poly1305_open` (text offsets 0x4a4c to 0x4a50). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT192X6 : List (BitVec 32) := [0xf10004c6#32]
noncomputable def iT192X6 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T192X6Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T192X6`
(function offsets 0x90c to 0x910 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T192X6Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT192X6 T.init).getD T.init

end AeadNoLeaksK10Kern.T192X6Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64AChain
/-! Generated by `gen.py`: segment `T64A`, function offsets 0xd80 to 0xd84 of
`chacha20_poly1305_open` (text offsets 0x4ec0 to 0x4ec4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64A : List (BitVec 32) := [0xf100405f#32]
noncomputable def iT64A : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64ARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64A`
(function offsets 0xd80 to 0xd84 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64ASeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x010#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT64A T.init).getD T.init

end AeadNoLeaksK10Kern.T64ASeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64BChain
/-! Generated by `gen.py`: segment `T64B`, function offsets 0xd88 to 0xda4 of
`chacha20_poly1305_open` (text offsets 0x4ec8 to 0x4ee4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64B : List (BitVec 32) := [0x4cdf7034#32, 0x6e201e94#32, 0x4c9f7014#32, 0x4ea51ca0#32, 0x4eaa1d45#32, 0x4eaf1dea#32, 0xd1004042#32]
noncomputable def iT64B : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0a#5 0x03#5 0x0a#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x03#5 0x0f#5 0x0a#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64BRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64B`
(function offsets 0xd88 to 0xda4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64BSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 5#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 10#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 15#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.q .init (.reg 1#5)) (.v 0#5)),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.add (.reg 0#5) 16#64),
  (.add (.reg 1#5) 16#64),
  (.sub (.reg 2#5) (.lit ((0x010#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 0#5)))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64B T.init).getD T.init

end AeadNoLeaksK10Kern.T64BSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64DChain
/-! Generated by `gen.py`: segment `T64D`, function offsets 0xcec to 0xcf0 of
`chacha20_poly1305_open` (text offsets 0x4e2c to 0x4e30). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64D : List (BitVec 32) := [0xf1000484#32]
noncomputable def iT64D : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64DRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64D`
(function offsets 0xcec to 0xcf0 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64DSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.sub (.reg 4#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 4#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT64D T.init).getD T.init

end AeadNoLeaksK10Kern.T64DSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64FChain
/-! Generated by `gen.py`: segment `T64F`, function offsets 0xd6c to 0xd80 of
`chacha20_poly1305_open` (text offsets 0x4eac to 0x4ec0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64F : List (BitVec 32) := [0x4eb88400#32, 0x4ebc84a5#32, 0x4ebd854a#32, 0x4ebe85ef#32, 0x4eb785ef#32]
noncomputable def iT64F : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x0f#5 0x0f#5) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64F`
(function offsets 0xd6c to 0xd80 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64FSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.v 0#5) (.v 24#5)),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.add4s (.v 5#5) (.v 28#5)),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.v 10#5) (.v 29#5)),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.add4s (.v 15#5) (.v 30#5)) (.v 23#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64F T.init).getD T.init

end AeadNoLeaksK10Kern.T64FSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64HChain
/-! Generated by `gen.py`: segment `T64H`, function offsets 0xcf0 to 0xd00 of
`chacha20_poly1305_open` (text offsets 0x4e30 to 0x4e40). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64H : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT64H : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64HRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64H`
(function offsets 0xcf0 to 0xd00 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64HSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.add (.reg 3#5) 0x0000000000000010#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)),
  (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))),
  (.ld .init (.reg 3#5)),
  (.ld .init (.add (.reg 3#5) 8#64)),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.ld .init (.add (.reg 3#5) 8#64)), (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT64H T.init).getD T.init

end AeadNoLeaksK10Kern.T64HSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64RChain
/-! Generated by `gen.py`: segment `T64R`, function offsets 0xc58 to 0xce4 of
`chacha20_poly1305_open` (text offsets 0x4d98 to 0x4e24). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64R : List (BitVec 32) := [0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0a414a#32, 0x6e0f61ef#32, 0x4ea58400#32, 0x6e201def#32, 0x6e6009ef#32, 0x4eaf854a#32, 0x6e2a1ca5#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x4eb48400#32, 0x6e201def#32, 0x4e1a01ef#32, 0x4eaf854a#32, 0x6e2a1e94#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0a414a#32, 0x6e0f21ef#32, 0xf10004c6#32]
noncomputable def iT64R : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64R`
(function offsets 0xc58 to 0xce4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `T64RSeg.P<k>` (`iT64RP<k>`, function offsets 0xc58, 0xc90, 0xcd4); `T64RSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

/-- Part 1 of `T64R`: function offsets 0xc58 to 0xc90. -/
noncomputable def iT64RP1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 2 of `T64R`: function offsets 0xc90 to 0xcd4. -/
noncomputable def iT64RP2 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x05#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTbl true 0x1a#5 0x0#2 false 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x05#5) ::
  (Arm64.Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x05#5) :: []

/-- Part 3 of `T64R`: function offsets 0xcd4 to 0xce4. -/
noncomputable def iT64RP3 : List Instr :=
  (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.T64RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64RP1 T.init).getD T.init

end AeadNoLeaksK10Kern.T64RSeg.P1

namespace AeadNoLeaksK10Kern.T64RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64RP2 T.init).getD T.init

end AeadNoLeaksK10Kern.T64RSeg.P2

namespace AeadNoLeaksK10Kern.T64RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.ext16 (.v 5#5) (.v 5#5) 12),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.ext16 (.v 10#5) (.v 10#5) 8),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.ext16 (.v 15#5) (.v 15#5) 4),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iT64RP3 T.init).getD T.init

end AeadNoLeaksK10Kern.T64RSeg.P3
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64SChain
/-! Generated by `gen.py`: segment `T64S`, function offsets 0xc34 to 0xc58 of
`chacha20_poly1305_open` (text offsets 0x4d74 to 0x4d98). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64S : List (BitVec 32) := [0x4eb81f00#32, 0x4ebc1f85#32, 0x4ebd1faa#32, 0x4ebe1fcf#32, 0x6e371ef7#32, 0x6e040737#32, 0x4eb785ef#32, 0xd2800146#32, 0xcb0400c6#32]
noncomputable def iT64S : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdInsDup true true 0x04#5 0x0#4 0x19#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x000a#16 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64SRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64S`
(function offsets 0xc34 to 0xc58 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64SSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 24#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 28#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 29#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.add4s (.v 30#5) (.insE 32 0 0 (.v 25#5) (.lit 0#128))),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.insE 32 0 0 (.v 25#5) (.lit 0#128)),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.sub (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.reg 4#5)),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64S T.init).getD T.init

end AeadNoLeaksK10Kern.T64SSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.TCmp1Chain
/-! Generated by `gen.py`: segment `TCmp1`, function offsets 0x678 to 0x680 of
`chacha20_poly1305_open` (text offsets 0x47b8 to 0x47c0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTCmp1 : List (BitVec 32) := [0xd344fc44#32, 0xf101005f#32]
noncomputable def iTCmp1 : List Instr :=
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) 4 63) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.TCmp1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TCmp1`
(function offsets 0x678 to 0x680 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.TCmp1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.lsr (.reg 2#5) 4),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iTCmp1 T.init).getD T.init

end AeadNoLeaksK10Kern.TCmp1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.TCmp2Chain
/-! Generated by `gen.py`: segment `TCmp2`, function offsets 0x684 to 0x688 of
`chacha20_poly1305_open` (text offsets 0x47c4 to 0x47c8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTCmp2 : List (BitVec 32) := [0xf102005f#32]
noncomputable def iTCmp2 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x080#12 false) :: []

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.TCmp2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TCmp2`
(function offsets 0x684 to 0x688 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.TCmp2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

noncomputable def V : List T.E := [(.v 0#5),
  (.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 5#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 10#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 15#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
  (.v 20#5),
  (.v 21#5),
  (.v 22#5),
  (.v 23#5),
  (.v 24#5),
  (.v 25#5),
  (.v 26#5),
  (.v 27#5),
  (.v 28#5),
  (.v 29#5),
  (.v 30#5),
  (.v 31#5)]
noncomputable def X : List T.A := [(.reg 0#5),
  (.reg 1#5),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.reg 16#5),
  (.reg 17#5),
  (.reg 18#5),
  (.reg 19#5),
  (.reg 20#5),
  (.reg 21#5),
  (.reg 22#5),
  (.reg 23#5),
  (.reg 24#5),
  (.reg 25#5),
  (.reg 26#5),
  (.reg 27#5),
  (.reg 28#5),
  (.reg 29#5),
  (.reg 30#5),
  (.reg 31#5)]
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x080#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iTCmp2 T.init).getD T.init

end AeadNoLeaksK10Kern.TCmp2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KeyRound
/-! # The key block's double round (`.Lopen_init_rounds` body, offsets 0x60–0xec) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O

open Arm64 AeadNoLeaksK10Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The rows `v0, v5, v10, v15` of a state. -/
noncomputable def rowsOf (s : State) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (s.vregs.regs 0#5, s.vregs.regs 5#5, s.vregs.regs 10#5, s.vregs.regs 15#5)

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frozen
set_option autoImplicit false
namespace AeadNoLeaksK10Kern.Frozen
open Arm64


/-- Keeping the cells of every read-execute byte. -/
noncomputable def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

noncomputable abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksK10Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Lib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the open kernel (copied from q724's seal TailLib)

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.L

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

/-! ## Permissions -/

/-! ## Values -/

/-! ## The ciphertext 16 bytes at a time -/

/-! ## One Poly1305 block on the registers -/

/-! ## `poly_mul` fetched at a text offset -/

noncomputable def pmIs : List Instr := polyMulWords.filterMap decode

/-! ## Memory at the labels -/

end AeadNoLeaksK10O.L
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KMath
/-! # Open kernel: ChaCha20 initial states, row vectors, keystream rows (from q724's seal `MainMath`)

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.KM

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The initial state of block `b`. -/
noncomputable def stB (c : Ctx) (b : Nat) : List (BitVec 32) := initState c.g.key (BitVec.ofNat 32 b) c.g.nonce

/-- Key and nonce words. -/
noncomputable def kw (c : Ctx) (i : Nat) : BitVec 32 := leWord c.g.key i
noncomputable def nw (c : Ctx) (i : Nat) : BitVec 32 := leWord c.g.nonce i

noncomputable def C0 : BitVec 32 := 0x61707865#32
noncomputable def C1 : BitVec 32 := 0x3320646e#32
noncomputable def C2 : BitVec 32 := 0x79622d32#32
noncomputable def C3 : BitVec 32 := 0x6b206574#32

/-! ## Rows as four lanes -/

/-! ## Slots -/

end AeadNoLeaksK10O.KM
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Carve
/-! # A read argument lying inside owned bytes, carved out as owned bytes

Copied from `ChachaPolyXGlue/Sep.lean` and `Calls.lean` (q726's glue proofs): `Det X y` (every heap of
`X` owns byte `y` with one value), `carve`/`uncarve`, and `arg_pkg` (their `nonce_pkg`): an argument
`argPre at_ s0 rs a bs` owned on its own or inside the regions of `X`, as owned bytes beside a rest
that gives both back. The kernels use it for the AD inside the output region (the `hash_ad` call). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern.C

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK10Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Every heap of `X` owns `y` read-write, with the same byte. -/
noncomputable def Det (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b)

/-- `X` without the bytes `a ↦ₛ bs`. -/
noncomputable def Sub (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⟨fun h => ∃ h1 : Heap, (a ↦ₛ bs).holds h1 ∧ h1.Disjoint h ∧ X.holds (h1.union h)⟩

end AeadNoLeaksK10Kern.C
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.V2Step
/-! # Stepping v2 extension words: the v2 fetch, and `LD4R {Vt.4S-Vt+3.4S}, [Xn]` (with and without `#16` post-index) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Port
open AeadNoLeaksK10Fw (P)

/-- `LD4R {Vt.4S, Vt+1.4S, Vt+2.4S, Vt+3.4S}, [Xn]` (`post = false`) or `..., [Xn], #16` (`post = true`):
the `simdLane` word (`Q = 1`, `R = 1`, opcode `111`, `size = 10`, `S = 0`). In `V2.isa` it is `.inr (.inl _)`. -/
noncomputable def ld4rL (post : Bool) (n vt : BitVec 5) : V2.SimdLaneInstr :=
  { isLoad := true, q := true, rBit := true, postIdx := post, rm := if post then 31#5 else 0#5,
    opcode := 7#3, sBit := false, size := 2#2, rn := .gpr n, vt := vt }

noncomputable def ld4rI (post : Bool) (n vt : BitVec 5) : V2.isa.Instr := .inr (.inl (ld4rL post n vt))

/-- The replicated 32-bit word at `a`: `v4 w w w w`. -/
noncomputable def rep4s (m : Memory) (a : BitVec 64) : BitVec 128 :=
  let w := (m.readSized .W32 false a).setWidth 32
  v4 w w w w

/-- The vector file after the four loads. -/
noncomputable def ld4rV (vf : VRegFile) (m : Memory) (a : BitVec 64) (vt : BitVec 5) : VRegFile :=
  (((vf.write vt (rep4s m a)).write (vt + 1#5) (rep4s m (a + 4#64))).write (vt + 2#5) (rep4s m (a + 8#64))).write
    (vt + 3#5) (rep4s m (a + 12#64))

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.T16Ok
/-! # The last partial block of the open kernel (`0xda8–0xe6c`)

`cbz x2, finalize`; then the `m = n - k < 16` remaining input bytes are gathered into `v20`
(backwards, `ldrb` pre-index on `x7`, `ext #15` rotating up) with the mask `v21` (`0xff` per
byte gathered); `and`, hashed as one padded block (`adds/adcs/adc` with `x15 = 1`, `poly_mul`),
xored with the keystream `v0` and stored one byte at a time (`umov`, `strb` post-index on `x0`,
`ext #1` rotating down). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace T16

/-! ## The store loop (`0xe5c–0xe6c`) -/

/-- `0xe5c` after `i` bytes of the last `m = n - k` stored. -/
structure SInv (c : Ctx) (k i : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xe5c
  k_le : k ≤ c.n
  i_lt : i < c.n - k
  lt : c.n - k < 16
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 (k + i)
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k - i)
  v20 : (vbytes (s.vregs.regs 20#5)).take (c.n - k - i) = c.pt.drop (k + i)
  poly : Poly c (c.x ++ pad16 c.x) s
  mem : s.mem ⊨ c.memK (k + i)

/-! ## The compose loop (`0xdc0–0xdd4`) -/

/-- The keystream bytes for the last partial block. -/
noncomputable def ks16 (c : Ctx) (k : Nat) : List (BitVec 8) := ((c.kb (1 + k / 64)).drop (k % 64)).take 16

/-- At offset `o` (`0xdc0` in the loop, `0xdd8` after it), `j` input bytes gathered. -/
structure CS (c : Ctx) (k j o : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt o
  k_le : k ≤ c.n
  k16 : k % 16 = 0
  lt : c.n - k < 16
  j_le : j ≤ c.n - k
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k - j)
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k)
  x7 : s.regs.regs 7#5 = c.g.io.inp + BitVec.ofNat 64 (c.n - j)
  v0 : vbytes (s.vregs.regs 0#5) = ks16 c k
  v20 : vbytes (s.vregs.regs 20#5) = c.x.drop (c.n - j) ++ List.replicate (16 - j) 0#8
  v21 : vbytes (s.vregs.regs 21#5) = List.replicate j 0xff#8 ++ List.replicate (16 - j) 0#8
  v22 : s.vregs.regs 22#5 = ~~~0#128
  poly : Poly c (c.x.take k) s
  mem : s.mem ⊨ c.memK k

/-! ## The padded block: `and`, hash, `poly_mul`, xor (`0xdd8–0xe58`) -/

end T16

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KeyOk
/-! # More than 128 bytes: the key block and the AD call (`0x48–0x10c`)

`mov v0, v24; mov v5, v28; mov v10, v29; mov v15, v30; mov x6, #10` (segment `KS`), ten double rounds
on the rows (`KeyRound`, `subs x6, x6, #1` included; `b.hi 0x60`), `add v0, v0, v24; add v5, v5, v28`,
the clamp `and v0, v0, v27`, `mov x16, v0.d[0]; mov x17, v0.d[1]; mov v27, v5` (`KF`): the Poly1305
key `r` (clamped) and `s` from the first 32 bytes of block 0. Then `bl .Lpoly_hash_ad_internal` and
`mov x3, x1` (`KM`): the main loop head with nothing written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace Key

/-! ## The clamp -/

noncomputable def clampM : BitVec 128 := 0x0ffffffc0ffffffc0ffffffc0fffffff#128

/-! ## The rounds loop (`0x60–0xec`) -/

/-- The loop head `0x60` (`o = 0x60`, `d < 10`) or its exit `0xf0` (`o = 0xf0`, `d = 10`) after `d`
double rounds; everything but `x6` and the rows as in `s1` (after `KS`). -/
structure RInv (c : Ctx) (s1 : State) (o d : Nat) (s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  pc : s.pc = c.pcAt o
  sp : s.sp = s1.sp
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (10 - d)
  xk : ∀ i : BitVec 5, i ≠ 6#5 → s.regs.regs i = s1.regs.regs i
  vk : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5)) → s.vregs.regs i = s1.vregs.regs i
  mem : s.mem = s1.mem
  rows : rowsOf s = rows (rounds d (KM.stB c 0))

/-! ## Feed-forward of rows 0 and 1 of block 0 -/

end Key

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainRound
/-! # The main loop's double round on five blocks (offsets 0x1f8–0x32c and 0x394–0x4bc) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O

open Arm64 AeadNoLeaksK10Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The sixteen registers of the four vertical blocks: `A` = v0–v3, `B` = v5–v8, `C` = v10–v13,
`D` = v15–v18. -/
noncomputable def vlist (s : State) : List (BitVec 128) :=
  [s.vregs.regs 0#5, s.vregs.regs 1#5, s.vregs.regs 2#5, s.vregs.regs 3#5,
   s.vregs.regs 5#5, s.vregs.regs 6#5, s.vregs.regs 7#5, s.vregs.regs 8#5,
   s.vregs.regs 10#5, s.vregs.regs 11#5, s.vregs.regs 12#5, s.vregs.regs 13#5,
   s.vregs.regs 15#5, s.vregs.regs 16#5, s.vregs.regs 17#5, s.vregs.regs 18#5]

/-- The rows of the fifth (horizontal) block: v4, v9, v14, v19. -/
noncomputable def hrow (s : State) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (s.vregs.regs 4#5, s.vregs.regs 9#5, s.vregs.regs 14#5, s.vregs.regs 19#5)

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainMath
/-! # Open main loop: keystream slots and the feed-forward (`0x4c8–0x5bc`; q724's seal `MainFFOk`)

The feed-forward code is word for word the seal's (`0x7c8–0x8bc` there). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Slot `j` holds keystream block `b`. -/
noncomputable def SlotOk (c : Ctx) (s : State) (j b : Nat) : Prop :=
  ∀ r, r < 4 → vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r + j))) = ((c.kb b).drop (16 * r)).take 16

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Hash
/-! # At most 128 bytes: the whole 16-byte blocks of the rest of the input (`0x138c–0x140c`)

`cbz x4, 0xd80`; `ldp x11, x12, [x3], #16`, `poly_add`, `poly_mul`, `sub x4, x4, #1`, `b 0x138c`.
On entry `k ∈ {0, 64}` bytes are written and hashed; the loop hashes the `⌊(n - k)/16⌋` whole blocks
after them, then goes to the 16-byte store loop with all whole blocks of `x` hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O.O128

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `0x138c` after `k ∈ {0, 64}` bytes written and `j` more whole blocks hashed. -/
structure HInv (c : Ctx) (k j : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0x138c
  k64 : k % 64 = 0
  k_le : k ≤ c.n
  lt : c.n - k ≤ 64
  j_le : j ≤ (c.n - k) / 16
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * j)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16 - j)
  rows : k < c.n → ∀ r, r < 4 →
    vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r))) = ((c.kb (1 + k / 64)).drop (16 * r)).take 16
  poly : Poly c (c.x.take (k + 16 * j)) s
  mem : s.mem ⊨ c.memK k

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainInvs
/-! # Open main loop: the states inside one pass (after q724's seal `MainInvs`, `MainBlk`)

`Core c k s`: what a pass from `0x110` keeps. `Mid c k p s`: `x3` at input byte `p`, the first `p`
input bytes hashed. The rounds loop has two entries: `0x180` hashes one block and falls into
`0x1f8`, whose body (`MainA` with a block's `poly_add`, `poly_mul`, `MainB` with `subs x7`) returns to
`0x180` on `b.gt`, else `subs x6; b.ge 0x1f8`, else exits at `0x4c8`. `AInv` is the state at `0x1f8`
after `d` double rounds and `h` blocks of the pass; `Bod e6 e7` the double rounds left. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Counters of the four vertical blocks of the pass at `k`. -/
noncomputable def ctr4 (k : Nat) : BitVec 128 :=
  v4 (BitVec.ofNat 32 (1 + k / 64)) (BitVec.ofNat 32 (2 + k / 64)) (BitVec.ofNat 32 (3 + k / 64))
    (BitVec.ofNat 32 (4 + k / 64))

structure Core (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  v24 : s.vregs.regs 24#5 = sigmaV
  v25 : s.vregs.regs 25#5 = ctr4 k
  v26 : s.vregs.regs 26#5 = rol8C
  v28 : s.vregs.regs 28#5 = keyV1 c
  v29 : s.vregs.regs 29#5 = keyV2 c
  v30 : s.vregs.regs 30#5 = ctrV c
  mem : s.mem ⊨ c.memK k

/-- The general registers a pass keeps. -/
noncomputable def KX (i : BitVec 5) : Prop := i.toNat ≤ 2 ∨ i.toNat = 5 ∨ 15 ≤ i.toNat

/-- The four vertical blocks and the horizontal block of the pass at `k`. -/
noncomputable def cols0 (c : Ctx) (k : Nat) : List (BitVec 128) :=
  cols (KM.stB c (1 + k / 64)) (KM.stB c (2 + k / 64)) (KM.stB c (3 + k / 64)) (KM.stB c (4 + k / 64))
noncomputable def rows0 (c : Ctx) (k : Nat) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  rows (KM.stB c (5 + k / 64))

/-- The general registers a Poly1305 block keeps (besides `x3`). -/
noncomputable def KP (i : BitVec 5) : Prop := i.toNat < 8 ∨ 14 < i.toNat

/-- Between Poly1305 blocks: `x3` at input byte `p`, the first `p` input bytes hashed. -/
structure Mid (c : Ctx) (k p : Nat) (s : State) : Prop where
  core : Core c k s
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 p
  poly : Poly c (c.x.take p) s

/-! ## The rounds loop -/

/-- Double rounds left at `0x1f8` with `x6 = e6`, `x7 = e7` (signed). -/
noncomputable def Bod (e6 e7 : Int) : Int := if 1 ≤ e7 then e7 + max e6 0 else e6 + 1
/-- Blocks the `0x180` entries still add. -/
noncomputable def Ex (e7 : Int) : Int := if 1 ≤ e7 then e7 - 1 else 0

/-- The loop-count arithmetic: `H` blocks in the pass, `d` rounds and `h` blocks done. -/
noncomputable def AAr (c : Ctx) (k H d h : Nat) (e6 e7 : Int) : Prop :=
  k + 16 * H ≤ c.n ∧ (d : Int) + Bod e6 e7 = 10 ∧ (h : Int) + Bod e6 e7 + Ex e7 = H ∧ (1 ≤ e7 ∨ 0 ≤ e6) ∧
    -100000000000 ≤ e6 ∧ e6 ≤ 20 ∧ -20 ≤ (d : Int) + e7 ∧ e7 ≤ 20

/-- `0x1f8`: `d` double rounds and `h` blocks done. -/
structure AInv (c : Ctx) (k d h : Nat) (e6 e7 : Int) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x1f8
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * h)
  x6 : s.regs.regs 6#5 = BitVec.ofInt 64 e6
  x7 : s.regs.regs 7#5 = BitVec.ofInt 64 e7
  vl : vlist s = Nat.iterate vdbl d (cols0 c k)
  hr : hrow s = Nat.iterate dblH d (rows0 c k)
  poly : Poly c (c.x.take (k + 16 * h)) s

/-- `0x4c8`: ten double rounds done, the pass's `H` blocks hashed. -/
structure XInv (c : Ctx) (k H : Nat) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x4c8
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * H)
  vl : vlist s = Nat.iterate vdbl 10 (cols0 c k)
  hr : hrow s = Nat.iterate dblH 10 (rows0 c k)
  poly : Poly c (c.x.take (k + 16 * H)) s

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainWrite
/-! # Open main loop: one 64-byte write (q724's seal `MainWrite`) (`ld1 {v20-v23}, [x1], #64`; xor with slot `j`;
`st1 {v20-v23}, [x0], #64`)

`WInv c k j r s`: before the `j`-th write of the pass at `k` (reference state `r` after `b.le`):
`x0, x1` at byte `k + 64 j`, the plaintext written up to there, the other registers as in `r`,
`v0–v19` as in `r`. `wstep` takes one write segment (given by its generated equations) to `j + 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Before write `j` of the pass at `k`; `r` the reference state. -/
structure WInv (c : Ctx) (k j : Nat) (r s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  sp : s.sp = c.sp1
  xk : ∀ i, i ≠ 0#5 → i ≠ 1#5 → s.regs.regs i = r.regs.regs i
  vk : ∀ i, i ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) → s.vregs.regs i = r.vregs.regs i
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 (k + 64 * j)
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 (k + 64 * j)
  mem : s.mem ⊨ c.memK (k + 64 * j)

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainEnd
/-! # Open main loop: the end of a pass (`0x4c8–0x670`)

From the loop exit `XInv c k H`: the feed-forward (`MainFF`) puts blocks `1 + k/64 … 5 + k/64` in the
slots; three 64-byte writes (`MainW0`–`MainW2`); `sub x2, #192`, slot 3 moved to slot 0, `cmp x2, #64`
(`MainMv3`), `b.lt 0xd80` (the 64-byte loop at `k + 192`); the fourth write, `sub x2, #64`, slot 4 to
slot 0, `cmp x2, #64` (`MainMv4`), `b.lt 0xd80` (at `k + 256`); the fifth write, `sub x2, #64`
(`MainSub`) and `b 0x110` with `MainInv c (k + 320) false`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The general registers the end of a pass keeps. -/
noncomputable def KE (i : BitVec 5) : Prop := i.toNat ≠ 0 ∧ i.toNat ≠ 1 ∧ i.toNat ≠ 2 ∧ i.toNat ≠ 11

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainSetup
/-! # Open main loop: the pass set-up (`0x118–0x15c`; q724's seal `MainSetup`, same code at `0x434`)

`adrp x11, .rodata; add x11, x11, :lo12:.rodata`, the four `ld4r` (sigma words from the constants,
key words from `data`, counter-0 word and nonce words from `data + 32`), the moves `v4 = v24`,
`v9 = v28`, `v14 = v29`, the vertical counters `v15 += v25`, `v19 = v30 + (v25[3] + 1, 0, 0, 0)`,
`sub x5, x5, #32`: the loop head with the initial states of blocks `1 + k/64 … 5 + k/64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Word loads -/

/-! ## Steps -/

/-- What a step of the set-up keeps or sets: run, code, `pc`, `sp`, memory, the register files. -/
structure SF (c : Ctx) (s0 X : State) (off : Nat) (R : BitVec 5 → BitVec 64) (V : BitVec 5 → BitVec 128) :
    Prop where
  run : X.status = .Running
  cl : c.p.CodeLoaded X.mem
  pc : X.pc = c.env.pl.base + BitVec.ofNat 64 off
  sp : X.sp = s0.sp
  mem : X.mem = s0.mem
  r : X.regs.regs = R
  v : X.vregs.regs = V

/-- The four lane-replicated loads of `ld4r` into `vt … vt+3`. -/
noncomputable def upd4 (V : BitVec 5 → BitVec 128) (m : Memory) (a : BitVec 64) (vt : BitVec 5) : BitVec 5 → BitVec 128 :=
  upd (upd (upd (upd V vt (rep4s m a)) (vt + 1#5) (rep4s m (a + 4#64))) (vt + 2#5) (rep4s m (a + 8#64)))
    (vt + 3#5) (rep4s m (a + 12#64))

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Chunk
/-! # At most 128 bytes, after the AD call (`0x1160–0x138c`)

`cmp x2, #64; b.lt 0x1384`. With at least 64 bytes: `ld1 {v20–v23}, [x1], #64`, the four blocks
hashed (`O128C1–C4` and `poly_mul` at `0x1180`, `0x11fc`, `0x1278`, `0x12f4`), xored with keystream
block 1 and stored (`O128C5`), block 2 moved into slot 0. Then `lsr x4, x2, #4; mov x3, x1`
(`O128H0`) and the 16-byte hash loop. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O.O128

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Keystream blocks 1 and 2 in slots 0 and 1. -/
noncomputable def Slots (c : Ctx) (s : State) : Prop :=
  ∀ r, r < 4 → vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r))) = ((c.kb 1).drop (16 * r)).take 16 ∧
    vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r + 1))) = ((c.kb 2).drop (16 * r)).take 16

/-- `0x1160`, after the AD call: nothing written, the AD hashed. -/
structure CInv (c : Ctx) (o : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt o
  n128 : c.n ≤ 128
  x0 : s.regs.regs 0#5 = c.g.io.out
  x1 : s.regs.regs 1#5 = c.g.io.inp
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 c.n
  slots : Slots c s
  poly : Poly c [] s
  mem : s.mem ⊨ c.memK 0

/-- Before `O128C{i+1}` (`i ≥ 1` blocks of the first 64 hashed; `O128C5` when `i = 4`). -/
structure ChInv (c : Ctx) (i : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt (0x11e8 + 0x7c * (i - 1))
  n64 : 64 ≤ c.n
  n128 : c.n ≤ 128
  x0 : s.regs.regs 0#5 = c.g.io.out
  x1 : s.regs.regs 1#5 = c.g.io.inp + 64#64
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 c.n
  v : ∀ j, j < 4 → vbytes (s.vregs.regs (BitVec.ofNat 5 (20 + j))) = (c.x.drop (16 * j)).take 16
  slots : Slots c s
  poly : Poly c (c.x.take (16 * i)) s
  mem : s.mem ⊨ c.memK 0

/-- `0x1384`: `k ∈ {0, 64}` bytes written and hashed. -/
structure PInv (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0x1384
  k64 : k % 64 = 0
  k_le : k ≤ c.n
  lt : c.n - k ≤ 64
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  rows : k < c.n → ∀ r, r < 4 →
    vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r))) = ((c.kb (1 + k / 64)).drop (16 * r)).take 16
  poly : Poly c (c.x.take k) s
  mem : s.mem ⊨ c.memK k

/-! ## The first block (`O128C1`, `poly_mul` at `0x1180`) -/

/-! ## Xor and store (`O128C5`) -/

/-! ## The branch at `0x1164` -/

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Math
/-! # At most 128 bytes: three horizontal blocks (after q724's seal `S128*`)

`O128S` (`0xf3c–0xf7c`): blocks A, B, C (rows `v_j, v_{5+j}, v_{10+j}, v_{15+j}`, `j = 0, 1, 2`) start
as the states of blocks 1, 2, 0. `O128R` is one double round on each. `O128F` (`0x111c–0x115c`):
the initial rows added back give keystream blocks 1 and 2 in slots 0 and 1, the first row of block 0
clamped into `x16, x17`, its second row (`s`) into `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.O128

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The rows of the block whose first row is `v_j`. -/
noncomputable def rowsJ (s : State) (j : Nat) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (s.vregs.regs (BitVec.ofNat 5 j), s.vregs.regs (BitVec.ofNat 5 (5 + j)),
    s.vregs.regs (BitVec.ofNat 5 (10 + j)), s.vregs.regs (BitVec.ofNat 5 (15 + j)))

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Front
/-! # At most 128 bytes: set-up, rounds, feed-forward, the AD call (`0xf3c–0x115c`)

The rounds loop is q724's seal `S128Loop` on the open kernel's offsets (`0xf7c–0x1118`, `b.hi 0xf7c`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O.O128

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The loop head `0xf7c` (`o = 0xf7c`, `d < 10`) or its exit `0x111c` (`d = 10`) after `d` double
rounds; everything but `x6` and the three blocks' rows as in `s1`. -/
structure RInv (c : Ctx) (s1 : State) (o d : Nat) (s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  pc : s.pc = c.pcAt o
  sp : s.sp = s1.sp
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (10 - d)
  xk : ∀ i : BitVec 5, i ≠ 6#5 → s.regs.regs i = s1.regs.regs i
  vk : ∀ i : BitVec 5,
    i ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) →
    s.vregs.regs i = s1.vregs.regs i
  mem : s.mem = s1.mem
  r0 : rowsJ s 0 = rows (rounds d (KM.stB c 1))
  r1 : rowsJ s 1 = rows (rounds d (KM.stB c 2))
  r2 : rowsJ s 2 = rows (rounds d (KM.stB c 0))

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.TailMath
/-! # Open tails (`.Lopen_tail_192/128/64`): rows, counters, the feed-forward

The tails run one, two or three horizontal blocks (rows `v_j, v_{5+j}, v_{10+j}, v_{15+j}`). The
counter vectors are `cv b = (b, 0, 0, 0)`: `ins v23.s[0], v25.s[0]` gives `cv (1 + k/64)` and adding
`ins v.d[0], x15` (`x15 = 1`) steps it. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.TM

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The counter vector `(b, 0, 0, 0)`. -/
noncomputable def cv (b : Nat) : BitVec 128 := v4 (BitVec.ofNat 32 b) 0#32 0#32 0#32

/-! ## Double rounds -/

end AeadNoLeaksK10O.TM
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Tail64
/-! # `.Lopen_tail_64` (`0xc34–0xd80`): one block, at most 64 bytes left

Set-up (`T64S`: block `1 + k/64` in rows `v0, v5, v10, v15`, `v23 = cv (1 + k/64)`,
`x6 = 10 - B` with `B = ⌊(n - k)/16⌋`). The loop at `0xc58`: a double round with `subs x6` (`T64R`),
`b.gt 0xc58`; `cbz x4, 0xd6c`; `subs x4` (`T64D`), one block hashed (`T64H`, `poly_mul` at
`0xd00`), `b 0xc58`. Ten double rounds and `B` blocks in all; the feed-forward (`T64F`) reaches
`0xd80` with `T64Inv c k`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.TL

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128 ML TM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Shared arithmetic -/

/-! ## `T64R` as one segment -/

/-! ## The loop -/

/-- `0xc58` after `d` double rounds and `j` blocks hashed. -/
structure L64 (c : Ctx) (k d j : Nat) (e6 : Int) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0xc58
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * j)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16 - j)
  x6 : s.regs.regs 6#5 = BitVec.ofInt 64 e6
  v23 : s.vregs.regs 23#5 = cv (1 + k / 64)
  rw : rowsJ s 0 = Nat.iterate dblH d (rows (stB c (1 + k / 64)))
  poly : Poly c (c.x.take (k + 16 * j)) s

noncomputable def A64 (c : Ctx) (k d j : Nat) (e6 : Int) : Prop :=
  k % 64 = 0 ∧ k < c.n ∧ c.n - k ≤ 64 ∧ j ≤ (c.n - k) / 16 ∧
    (d : Int) + max e6 1 + (((c.n - k) / 16 - j : Nat) : Int) = 10 ∧ -20 ≤ (d : Int) + e6 ∧ e6 ≤ 20

end AeadNoLeaksK10O.TL
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Tail128
/-! # `.Lopen_tail_128` (`0xa0c–0xc34`): two blocks, `64 < n - k ≤ 128`

Set-up (`T128S`): slot 0 holds block `2 + k/64`, slot 1 block `1 + k/64`; `v22 = cv (2 + k/64)`,
`v23 = cv (1 + k/64)`, `x6 = 10 - B`. The loop at `0xa50` is the one of the 64-byte tail with two
blocks. After ten double rounds the feed-forward (`T128F`), slot 1 is written over the input at `k`
(`T128W`), `x2 -= 64` (`T128E`), and `b 0xd80` reaches `T64Inv c (k + 64)` with block `2 + k/64` in
slot 0. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.TL

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128 ML TM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## `T128R` as one segment -/

/-! ## The loop -/

/-- `0xa50` after `d` double rounds and `j` blocks hashed. -/
structure L128 (c : Ctx) (k d j : Nat) (e6 : Int) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0xa50
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * j)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16 - j)
  x6 : s.regs.regs 6#5 = BitVec.ofInt 64 e6
  v22 : s.vregs.regs 22#5 = cv (1 + k / 64 + 1)
  v23 : s.vregs.regs 23#5 = cv (1 + k / 64)
  rw0 : rowsJ s 0 = Nat.iterate dblH d (rows (stB c (1 + k / 64 + 1)))
  rw1 : rowsJ s 1 = Nat.iterate dblH d (rows (stB c (1 + k / 64)))
  poly : Poly c (c.x.take (k + 16 * j)) s

noncomputable def A128 (c : Ctx) (k d j : Nat) (e6 : Int) : Prop :=
  k % 64 = 0 ∧ k + 64 < c.n ∧ c.n - k ≤ 128 ∧ j ≤ (c.n - k) / 16 ∧
    (d : Int) + max e6 1 + (((c.n - k) / 16 - j : Nat) : Int) = 10 ∧ -20 ≤ (d : Int) + e6 ∧ e6 ≤ 20

end AeadNoLeaksK10O.TL
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Tail192
/-! # The 192-byte tail (`0x68c–0xa08`): three blocks, `128 < n - k < 192`

Set-up (`T192S`): slot 0 holds block `3 + k/64`, slot 1 block `1 + k/64`, slot 2 block `2 + k/64`;
`v21, v22, v23` their counters; `x7 = m = min B 10`, `x4 = B - m`, `x6 = 10 - B`. After `cbz x7` (never
taken) the loop hashes one block at `0x6f4`, runs a double round at `0x76c`, and goes back to `0x6f4`
while `x7 > 0`; then `x6` counts the remaining double rounds (`b.ge 0x76c`). The loop at `0x914`
hashes the `B - m` blocks left. The feed-forward (`T192F`), the writes of slots 1 and 2 (`T192W1`,
`T192W2`), `x2 -= 128` and `b 0xd80` reach `T64Inv c (k + 128)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.TL

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128 ML TM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Arithmetic -/

/-! ## `T192R` as one segment -/

/-! ## The exit: `0x998` -/

/-! ## The hash loop at `0x914` -/

structure H192 (c : Ctx) (k h : Nat) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x914
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * h)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16 - h)
  v21 : s.vregs.regs 21#5 = cv (1 + k / 64 + 1 + 1)
  v22 : s.vregs.regs 22#5 = cv (1 + k / 64 + 1)
  v23 : s.vregs.regs 23#5 = cv (1 + k / 64)
  rw0 : rowsJ s 0 = rows (rounds 10 (stB c (1 + k / 64 + 1 + 1)))
  rw1 : rowsJ s 1 = rows (rounds 10 (stB c (1 + k / 64)))
  rw2 : rowsJ s 2 = rows (rounds 10 (stB c (1 + k / 64 + 1)))
  poly : Poly c (c.x.take (k + 16 * h)) s

end AeadNoLeaksK10O.TL
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Tail192L
/-! # The 192-byte tail: the rounds loop at `0x76c` and the entry `0x68c` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.TL

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128 ML TM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `0x76c` after `d` double rounds and `h` blocks hashed; `m = min B 10` blocks are hashed in this
loop, `B - m` after it. -/
structure L192 (c : Ctx) (k m d h : Nat) (e6 e7 : Int) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x76c
  x3 : s.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 (k + 16 * h)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16 - m)
  x6 : s.regs.regs 6#5 = BitVec.ofInt 64 e6
  x7 : s.regs.regs 7#5 = BitVec.ofInt 64 e7
  v21 : s.vregs.regs 21#5 = cv (1 + k / 64 + 1 + 1)
  v22 : s.vregs.regs 22#5 = cv (1 + k / 64 + 1)
  v23 : s.vregs.regs 23#5 = cv (1 + k / 64)
  rw0 : rowsJ s 0 = Nat.iterate dblH d (rows (stB c (1 + k / 64 + 1 + 1)))
  rw1 : rowsJ s 1 = Nat.iterate dblH d (rows (stB c (1 + k / 64)))
  rw2 : rowsJ s 2 = Nat.iterate dblH d (rows (stB c (1 + k / 64 + 1)))
  poly : Poly c (c.x.take (k + 16 * h)) s

/-- Double rounds left at `0x76c`. -/
noncomputable def R192 (e6 e7 : Int) : Int := (if 1 ≤ e7 then e7 else 1) + max e6 0

noncomputable def A192 (c : Ctx) (k m d h : Nat) (e6 e7 : Int) : Prop :=
  k % 64 = 0 ∧ k + 128 < c.n ∧ c.n - k < 192 ∧ m ≤ (c.n - k) / 16 ∧ (d : Int) + R192 e6 e7 = 10 ∧
    (h : Int) + max (e7 - 1) 0 = m ∧ -20 ≤ (d : Int) + e6 ∧ e6 ≤ 20 ∧ -20 ≤ (d : Int) + e7 ∧ e7 ≤ 20

end AeadNoLeaksK10O.TL
end



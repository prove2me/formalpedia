-- Prove2me | Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve
-- name    : AeadNoLeaksBoringssl_KsealCarve
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-11T03:08:17.21086+00:00
-- url     : https://prove2.me/theorems/1c547620-b0c2-5fdd-a1ef-cffec7496349
-- title:
--   Definitions for the proof of chacha20_poly1305_seal (no leaks)
-- statement:
--   The definitions the pieces of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_seal` share: the separation-logic and stepping lemmas, the segment programs, and the invariants at the labels of BoringSSL's AArch64 seal kernel (`crypto/cipher/asm/chacha20_poly1305_armv8.pl`). They are those of the ChaCha20-Poly1305 mission's proof of the same function, under this mission's environment condition `EnvOk`, with `Reach` also requiring that the execution trace is unchanged (lemma `AeadNoLeaksK9Tr.trace_exec`: no instruction but `svc` writes it).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_seal

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439

section
set_option autoImplicit false


namespace AeadNoLeaksK9Tr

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

end AeadNoLeaksK9Tr
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.SepCore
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
-- module Solutions.ChachaPoly2KsealC.Fw.Pieces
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
-- module Solutions.ChachaPoly2KsealC.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw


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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Program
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

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Call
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

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.PolyMath
/-! # The Poly1305 block multiplication of `chacha20_poly1305_armv8.pl`, as arithmetic

The macro `poly_mul` (26 instructions, registers `x8`–`x14`, `r = x16 + 2^64 x17`) multiplies the
accumulator `h = x8 + 2^64 x9 + 2^128 x10` by `r` and partially reduces modulo `2^130 - 5`.
`polyMulOut h0 h1 h2 r0 r1` is the triple it leaves in `x8, x9, x10`, written instruction by
instruction with the semantics' own `AddWithCarry64`; `polyMulOut_spec` says that its value is
`h * r - (2^130 - 5) * H` for some `H` and its top limb is at most `4`, when `h2 ≤ 7` and
`r0, r1 < 2^60` (a clamped `r`). -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.PolyStep
/-! # `poly_mul` as one step of a run

The 26 instructions of the `poly_mul` macro of `chacha20_poly1305_armv8.pl` (`polyMulWords`;
`mul`/`umulh`/`adds`/`adcs`/`adc`/`and`/`extr`/`lsr` on `x8`–`x14`, `r` in `x16`, `x17`), wherever
they are fetched (`hf`), take the registers `r` to `polyMulR r`: `x8, x9, x10` the reduced product
(`polyMulRegs`, whose arithmetic is `polyMulRegs_spec`), `x11`–`x14` scratch, every other register
unchanged (`polyMulR_other`). `reach_polyMul` is the step; `polyMul_acc` the value it leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
noncomputable def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
noncomputable def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Port.Base
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Port

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksK9Fw (P)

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

end AeadNoLeaksK9Port
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Port.Steps
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Port

open Arm64 Arm64.Obj
open AeadNoLeaksK9Fw (P lo hi )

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

end AeadNoLeaksK9Port
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Carve
/-! # A read argument lying inside owned bytes, carved out as owned bytes

Copied from `ChachaPolyXGlue/Sep.lean` and `Calls.lean` (q726's glue proofs): `Det X y` (every heap of
`X` owns byte `y` with one value), `carve`/`uncarve`, and `arg_pkg` (their `nonce_pkg`): an argument
`argPre at_ s0 rs a bs` owned on its own or inside the regions of `X`, as owned bytes beside a rest
that gives both back. The kernels use it for the AD inside the output region (the `hash_ad` call). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.C

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Every heap of `X` owns `y` read-write, with the same byte. -/
noncomputable def Det (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b)

/-- `X` without the bytes `a ↦ₛ bs`. -/
noncomputable def Sub (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⟨fun h => ∃ h1 : Heap, (a ↦ₛ bs).holds h1 ∧ h1.Disjoint h ∧ X.holds (h1.union h)⟩

end AeadNoLeaksK9Kern.C
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Ops
/-! # Named operations of the ChaCha20-Poly1305 AArch64 kernels, definitionally what the semantics computes

Shared by the seal (q724) and open (q725) kernel proofs. The symbolic executor (`Sym.lean`) states the
register results of a straight-line segment with these, over the entry values `s.vregs.regs k : BitVec 128`
and `s.regs.regs n : BitVec 64`; the math (`ChachaMath`, `PolyMath`) is stated about them.
Each definition is the semantics' own expression for the concrete instruction shape (copied from
`Arm64.execInstWithSvc` with the encoding's parameters), so the executor's soundness holds by `rfl`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frozen
set_option autoImplicit false
namespace AeadNoLeaksK9Kern.Frozen
open Arm64


/-- Keeping the cells of every read-execute byte. -/
noncomputable def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

noncomputable abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksK9Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The buffers after the first `j` bytes of `y` are written. -/
noncomputable def ioMid (b : IoBuf) (y : List (BitVec 8)) (j : Nat) : SepProp :=
  match b.mode with
  | .inPlace => b.out ↦ₛ (y.take j ++ b.o.drop j)
  | .separate ro => bytesIn ro b.inp b.x ∗ (b.out ↦ₛ (y.take j ++ b.o.drop j))
  | .overlap => ⌜False⌝

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.PolyRegs
/-! # Poly1305 register arithmetic of the AEAD kernels around `poly_mul`

`poly_add` (`adds x8, x8, m0; adcs x9, x9, m1; adc x10, x10, x15` with `x15 = 1`) adds a 16-byte
block and `2^128` exactly; the final reduction (`adds x11, x8, #5; sbcs x12, x9, -1; sbcs x13, x10, 3;
csel .. hs`) leaves `acc mod p` in its low 128 bits; `adds/adcs` with `s` gives the tag. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw Poly1305Boringssl

/-- The accumulator value of three limbs. -/
noncomputable def acc3 (a0 a1 a2 : BitVec 64) : Nat := a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Seal.Init5Chain
/-! Generated by `gen.py`: segment `Init5`, function offsets 0x80 to 0x2c8 of
`chacha20_poly1305_seal` (text offsets 0x3040 to 0x3288). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wInit5 : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea98484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a52#32, 0x6e600a73#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6e2d1d08#32, 0x6e2e1d29#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c0528#32, 0x6f2c5528#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x4ea78463#32, 0x4ea88484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0252#32, 0x4e1a0273#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2e1d08#32, 0x6f270509#32, 0x6f275509#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e092129#32, 0x6e0e41ce#32, 0x6e136273#32, 0x4ea68400#32, 0x4ea78421#32, 0x4ea88442#32, 0x4ea58463#32, 0x4ea98484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x6e600a52#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a73#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2a1d08#32, 0x6e2b1ca5#32, 0x6e2e1d29#32, 0x6f2c04d4#32, 0x6f2c54d4#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c04a8#32, 0x6f2c54a8#32, 0x6f2c0525#32, 0x6f2c5525#32, 0x4eb48400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea58484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x4e1a0252#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0273#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1e94#32, 0x6e2d1cc6#32, 0x6e2a1ce7#32, 0x6e2b1d08#32, 0x6e2e1ca5#32, 0x6f2704a9#32, 0x6f2754a9#32, 0x6f270505#32, 0x6f275505#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f270686#32, 0x6f275686#32, 0x6e096129#32, 0x6e0e41ce#32, 0x6e132273#32]
noncomputable def iInit5 : List Instr :=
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
  (Arm64.Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Sym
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

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw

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
  | .insE esize dst src n d => AeadNoLeaksK9Kern.insE esize dst src (n.den s) (d.den s)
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
end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.V2Step
/-! # Stepping v2 extension words: the v2 fetch, and `LD4R {Vt.4S-Vt+3.4S}, [Xn]` (with and without `#16` post-index) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Port
open AeadNoLeaksK9Fw (P)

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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Every heap satisfying `P` is below `2^48`. -/
noncomputable def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

end AeadNoLeaksK9Kern.W
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Blue
/-! # Seal kernel: the run context and the state at each label

`chacha20_poly1305_seal` (text offset `0x2fc0`, offsets below are from the function's start).
Each label lemma (in its own module) proves `Reach … s c.Q` from the label's invariant, citing the
lemmas of the labels the code goes to next. The proof runs backwards: finalize, extra-ciphertext
hash, 16-byte tail, 64-byte tail, main loop, the two set-up paths, the entry.

Blocks of keystream: `c.kb j = chacha20Block key j nonce`; block `0` is the Poly1305 key, the
ciphertext of bytes `[64 i, 64 i + 64)` uses block `1 + i`. A *slot* `j` (0–4) is the four vector
registers `v_j, v_{5+j}, v_{10+j}, v_{15+j}`; row `r` of a slot holds bytes `[16 r, 16 r + 16)` of a
block. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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
noncomputable abbrev Q : State → Prop := Done c.env.pl (kernelSealSpec 80) c.g c.R c.s0
/-- The address of function offset `k`. -/
noncomputable def pcAt (k : Nat) : BitVec 64 := c.env.pl.base + BitVec.ofNat 64 (0x2fc0 + k)
noncomputable def n : Nat := c.g.io.x.length
noncomputable def ct : List (BitVec 8) := chacha20Encrypt c.g.key 1#32 c.g.nonce c.g.io.x
/-- The ciphertext followed by the extra ciphertext: what is tagged after the AD. -/
noncomputable def st : List (BitVec 8) := c.ct ++ c.g.ex
noncomputable def kb (j : Nat) : List (BitVec 8) := chacha20Block c.g.key (BitVec.ofNat 32 j) c.g.nonce
noncomputable def rN : Nat := clamp (leBytesToNum ((c.kb 0).take 16))
noncomputable def sN : Nat := leBytesToNum (((c.kb 0).drop 16).take 16)
/-- The AD with its padding: what `.Lpoly_hash_ad_internal` hashes. -/
noncomputable def adP : List (BitVec 8) := c.g.ad ++ pad16 c.g.ad
noncomputable def sp1 : BitVec 64 := c.s0.sp - 80#64
noncomputable def data : BitVec 64 := c.s0.regs.regs 5#5
noncomputable def adPtr : BitVec 64 := c.s0.regs.regs 3#5
noncomputable def dataBytes : List (BitVec 8) :=
  c.g.key ++ zeros 4 ++ c.g.nonce ++ leN 8 c.g.exPtr.toNat ++ leN 8 c.g.ex.length

/-- Memory owned besides the buffers and the AD: `data`, the extra ciphertext, the saved frame,
the lent data, the caller's frame `R`. -/
noncomputable def rest : SepProp :=
  (c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
    (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R

/-- Memory after the AD call, the first `k` ciphertext bytes written. -/
noncomputable def memK (k : Nat) : SepProp :=
  ioMid c.g.io c.ct k ∗ argPost c.g.adAt c.adPtr c.g.ad ∗ c.rest

/-- Memory before the AD call (nothing written; the AD as on entry), all but `R` in user space. -/
noncomputable def memPre : SepProp :=
  UserSpace.within (ioMid c.g.io c.ct 0 ∗ argPre c.g.adAt c.s0 c.g.outRegion c.adPtr c.g.ad ∗
    (c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
    (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl) ∗ c.R

end Ctx

/-- What holds for the whole run: the entry hypotheses of `codeOk_of`. -/
structure Hyp (c : Ctx) : Prop where
  entry : EntryOk c.cpu c.env c.ex (c.env.pl.base + BitVec.ofNat 64 0x2fc0) (kernelSealSpec 80) c.g c.R c.s0
  within : c.s0.mem ⊨ UserSpace.within ((kernelSealSpec 80).pre c.g c.s0 ∗ Lent c.env.pl) ∗ c.R

/-- 128-bit little-endian value of 16 bytes. -/
noncomputable def ofLe (bs : List (BitVec 8)) : BitVec 128 := BitVec.ofNat 128 (leBytesToNum bs)

/-- The lengths block `ad_len ‖ n + |ex|` as `v31` holds it. -/
noncomputable def lenV (c : Ctx) : BitVec 128 :=
  BitVec.ofNat 64 (c.n + c.g.ex.length) ++ BitVec.ofNat 64 c.g.ad.length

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

/-- Slot `j` holds keystream block `b`. -/
noncomputable def SlotOk (c : Ctx) (s : State) (j b : Nat) : Prop :=
  ∀ r, r < 4 → vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r + j))) = ((c.kb b).drop (16 * r)).take 16

/-! ## The labels -/

/-- `0xe80` (finalize): all of `st ++ pad16 st` hashed; `x5 = data`; ciphertext written. -/
structure FinInv (c : Ctx) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xe80
  poly : Poly c (c.st ++ pad16 c.st) s
  mem : s.mem ⊨ c.memK c.n

/-- `0xd50` (hash the extra ciphertext from offset `t`): `x3 = exPtr + t`, `x4 = |ex| - t`;
hashing `ex.drop t` with its padding from the accumulator gives the full stream's value. -/
structure HxInv (c : Ctx) (t : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xd50
  t_le : t ≤ c.g.ex.length
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 t
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - t)
  key : keyR s.regs.regs = c.rN
  k16 : (s.regs.regs 16#5).toNat < 2 ^ 60
  k17 : (s.regs.regs 17#5).toNat < 2 ^ 60
  v27 : s.vregs.regs 27#5 = BitVec.ofNat 128 c.sN
  a10 : (s.regs.regs 10#5).toNat ≤ 4
  acc : accumulate c.rN (accR s.regs.regs) (c.g.ex.drop t ++ pad16 (c.g.ex.drop t)) % p1305 =
    accumulate c.rN 0 (c.adP ++ (c.st ++ pad16 c.st)) % p1305
  mem : s.mem ⊨ c.memK c.n

/-- `0xc4c` (the last partial block): `k` bytes written, `k % 16 = 0`, `n - k < 16`, `x3 = exPtr`,
`x4 = |ex|`, `v0` the next 16 keystream bytes (when `k < n`). -/
structure T16Inv (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xc4c
  k16 : k % 16 = 0
  k_le : k ≤ c.n
  lt : c.n - k < 16
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.exPtr
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 c.g.ex.length
  v0 : k < c.n → vbytes (s.vregs.regs 0#5) = ((c.kb (1 + k / 64)).drop (k % 64)).take 16
  poly : Poly c (c.ct.take k) s
  mem : s.mem ⊨ c.memK k

/-- `0xba4` (16-byte loop): `k % 16 = 0`, the rest of the input within the current block; rows
`v0, v5, v10, v15` hold that block from byte `k % 64` on. -/
structure T64Inv (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0xba4
  k16 : k % 16 = 0
  k_le : k ≤ c.n
  lt : c.n - k + k % 64 < 64
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  rows : k < c.n → ∀ r, r < 4 - (k % 64) / 16 →
    vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * r))) = ((c.kb (1 + k / 64)).drop (k % 64 + 16 * r)).take 16
  poly : Poly c (c.ct.take k) s
  mem : s.mem ⊨ c.memK k

/-- `0xd94c`… `0x94c` (64-byte loop): `k % 64 = 0`, slots `0 … m-1` hold the next `m` blocks,
which cover the rest of the input. -/
structure TailInv (c : Ctx) (k m : Nat) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0x94c
  k64 : k % 64 = 0
  k_le : k ≤ c.n
  m5 : m ≤ 5
  cover : c.n - k ≤ 64 * m
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  slots : ∀ j, j < m → SlotOk c s j (1 + k / 64 + j)
  poly : Poly c (c.ct.take k) s
  mem : s.mem ⊨ c.memK k

/-- The constant rows of the state: `"expand 32-byte k"`, the key halves, counter 0 and nonce. -/
noncomputable def sigmaV : BitVec 128 := 0x6b20657479622d323320646e61707865#128
noncomputable def keyV1 (c : Ctx) : BitVec 128 := ofLe (c.g.key.take 16)
noncomputable def keyV2 (c : Ctx) : BitVec 128 := ofLe (c.g.key.drop 16)
noncomputable def ctrV (c : Ctx) : BitVec 128 := ofLe (zeros 4 ++ c.g.nonce)

/-- `0x434` (main loop head), `k ≥ 256` bytes written, the next blocks `1 + k/64 …`; `first`: the
first pass (256 written bytes not yet hashed, `x6 = 4, x7 = 6`), else 320 (`x6 = 0, x7 = 10`).
`x3` points at the first unhashed ciphertext byte. -/
structure MainInv (c : Ctx) (k : Nat) (first : Bool) (s : State) : Prop where
  fix : Fix c s
  pc : s.pc = c.pcAt 0x434
  k64 : k % 64 = 0
  k_ge : (if first then 256 else 576) ≤ k
  k_lt : k < c.n
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.io.out + BitVec.ofNat 64 (k - if first then 256 else 320)
  x6 : s.regs.regs 6#5 = if first then 4#64 else 0#64
  x7 : s.regs.regs 7#5 = if first then 6#64 else 10#64
  v24 : s.vregs.regs 24#5 = sigmaV
  v25 : s.vregs.regs 25#5 = v4 (BitVec.ofNat 32 (1 + k / 64)) (BitVec.ofNat 32 (2 + k / 64))
    (BitVec.ofNat 32 (3 + k / 64)) (BitVec.ofNat 32 (4 + k / 64))
  v26 : s.vregs.regs 26#5 = rol8C
  v28 : s.vregs.regs 28#5 = keyV1 c
  v29 : s.vregs.regs 29#5 = keyV2 c
  v30 : s.vregs.regs 30#5 = ctrV c
  poly : Poly c (c.ct.take (k - if first then 256 else 320)) s
  mem : s.mem ⊨ c.memK k

/-- Before the AD call, after the prologue and the set-up at `0x18–0x44`: `x0–x4` as on entry,
the accumulator zero, `v24–v27` the constant table, `v28–v30` the state rows, `v31` the lengths. -/
structure PreInv (c : Ctx) (off : Nat) (s : State) : Prop where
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
  mem : s.mem ⊨ c.memPre

/-! ## Continuations: "from every state satisfying the label's invariant the run reaches `c.Q`" -/

noncomputable def KFin (c : Ctx) : Prop := ∀ s, FinInv c s → Reach c.cpu c.p s c.Q
noncomputable def KHx (c : Ctx) : Prop := ∀ t s, HxInv c t s → Reach c.cpu c.p s c.Q
noncomputable def KT16 (c : Ctx) : Prop := ∀ k s, T16Inv c k s → Reach c.cpu c.p s c.Q
noncomputable def KT64 (c : Ctx) : Prop := ∀ k s, T64Inv c k s → Reach c.cpu c.p s c.Q
noncomputable def KTail (c : Ctx) : Prop := ∀ k m s, TailInv c k m s → Reach c.cpu c.p s c.Q
noncomputable def KMain (c : Ctx) : Prop := ∀ k first s, MainInv c k first s → Reach c.cpu c.p s c.Q
/-- `x11` (the constant table, set by the relocated `adr` at `0x18`) is the `ld4r` base at `0x50`. -/
noncomputable def KInit5 (c : Ctx) : Prop :=
  ∀ s, PreInv c 0x50 s → s.regs.regs 11#5 = c.env.pl.ρ kconstSym → 128 < c.n → Reach c.cpu c.p s c.Q
noncomputable def KS128 (c : Ctx) : Prop := ∀ s, PreInv c 0xf4c s → c.n ≤ 128 → Reach c.cpu c.p s c.Q

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailLib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the seal kernel

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.TB

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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

/-! ## Chained Poly1305 blocks and `poly_mul` as a step -/

/-- The register file's accumulator after `adP ++ msg`, with the key and `x15 = 1`. -/
noncomputable def AccOk (c : Ctx) (msg : List (BitVec 8)) (r : BitVec 5 → BitVec 64) : Prop :=
  accR r % p1305 = accumulate c.rN 0 (c.adP ++ msg) % p1305 ∧ keyR r = c.rN ∧
    (r 16#5).toNat < 2 ^ 60 ∧ (r 17#5).toNat < 2 ^ 60 ∧ (r 10#5).toNat ≤ 4 ∧ r 15#5 = 1#64

/-! ## 64 bytes at a time -/

end AeadNoLeaksK9S.TB
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.EntryMem
/-! # The seal kernel's entry memory

From `Hyp.within` (`UserSpace.within (pre ∗ Lent) ∗ R`): the frame's 80 bytes on their own (with
their `Range`), beside `within Y ∗ R`, `Y` the buffers, the AD, `data`, the extra ciphertext and the
lent data with the output buffer as `ioMid … 0`. After the prologue the frame holds `saved …`; it is
put back under `within` (same footprint) to give `memPre`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.EntryM

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern AeadNoLeaksK9Kern.W
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

variable (c : Ctx)

/-- Everything but the frame and `R`. -/
noncomputable def Y : SepProp :=
  ioMid c.g.io c.ct 0 ∗ argPre c.g.adAt c.s0 c.g.outRegion c.adPtr c.g.ad ∗
    (c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗ Lent c.env.pl

end AeadNoLeaksK9S.EntryM
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.FinHxCode
/-! # The code of the seal kernel from `0xd50` to `0xf4c` (extra ciphertext, finalize, epilogue)

`wT`: the 127 words at function offsets `0xd50 … 0xf48`; `At pl o` the address of function offset
`o`; `go`: one instruction at an offset in that range; `polyBlk`: the block `umov x11/x12` of a
vector register, `poly_add`, `poly_mul` (at `0xd60`, `0xe04`, `0xe80`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The words at function offsets `0xd50 … 0xf48`. -/
noncomputable def wT : List (BitVec 32) :=
  [0xb4000984#32, 0xf100409f#32, 0x5400046b#32, 0x4cdf7074#32, 0x4e083e8b#32, 0x4e183e8c#32,
   0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32, 0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32,
   0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32, 0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32,
   0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32, 0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32,
   0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32, 0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32,
   0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32, 0xba0c0129#32, 0x9a1f014a#32, 0xd1004084#32,
   0x17ffffdd#32, 0xb40004e4#32, 0x6e341e94#32, 0x8b040063#32, 0x6e147a94#32, 0x385ffc6b#32,
   0x4e011d74#32, 0xf1000484#32, 0x54ffff8c#32, 0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32,
   0xba0c0129#32, 0x9a0f014a#32, 0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32, 0x9bd07d2e#32,
   0xab0d018c#32, 0x9b107d4d#32, 0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32, 0xab0e018c#32,
   0x9b117d2e#32, 0x9bd17d29#32, 0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32, 0xab0e01ad#32,
   0x9a1f014e#32, 0x924005aa#32, 0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32, 0xd342fdcb#32,
   0x9a0b01c9#32, 0xab0d0108#32, 0xba0c0129#32, 0x9a1f014a#32, 0x4e083feb#32, 0x4e183fec#32,
   0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32, 0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32,
   0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32, 0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32,
   0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32, 0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32,
   0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32, 0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32,
   0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32, 0xba0c0129#32, 0x9a1f014a#32, 0xcb0f03ec#32,
   0xb24007ed#32, 0xb100150b#32, 0xfa0c012c#32, 0xfa0d014d#32, 0x9a882168#32, 0x9a892189#32,
   0x9a8a21aa#32, 0x4e083f6b#32, 0x4e183f6c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32,
   0xa90024a8#32, 0x6d4127e8#32, 0x6d422fea#32, 0x6d4337ec#32, 0x6d443fee#32, 0xa8c57bfd#32,
   0xd65f03c0#32]

noncomputable abbrev FT : Nat := 0x2fc0 + 0xd50

/-- The address of function offset `o`. -/
noncomputable def At (pl : Placement) (o : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (0x2fc0 + o)

section run
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- The capability bits. -/
noncomputable abbrev bits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

/-- The registers outside `x8`–`x14` kept. -/
noncomputable def Keep814 (r r' : BitVec 5 → BitVec 64) : Prop := ∀ i : BitVec 5, (i.toNat < 8 ∨ 14 < i.toNat) → r' i = r i

end run

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.EnSetupChain
/-! Generated by `gen.py`: segment `EnSetup`, function offsets 0x20 to 0x4c of
`chacha20_poly1305_seal` (text offsets 0x2fe0 to 0x300c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wEnSetup : List (BitVec 32) := [0x4c402178#32, 0x4c4060bc#32, 0xd280002f#32, 0xd2800008#32, 0xd2800009#32, 0xd280000a#32, 0xf9401cac#32, 0x8b02018c#32, 0x4e081c9f#32, 0x4e181d9f#32, 0xf102005f#32]
noncomputable def iEnSetup : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x0b#5) false 0x00#5 0x18#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 3 (Arm64.Reg.gpr 0x05#5) false 0x00#5 0x1c#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x08#5) 0x0000#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x09#5) 0x0000#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0000#16 0) ::
  (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x05#5) 0x0000000000000038#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x04#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0c#5 0x1f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x080#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.EnSetupRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `EnSetup`
(function offsets 0x20 to 0x4c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.EnSetupSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.insX 64 1 (.addr (.ld .init (.add (.reg 5#5) 0x0000000000000038#64)) (.reg 2#5)) (.insX 64 0 (.reg 4#5) (.v 31#5)))]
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
  (.addr (.ld .init (.add (.reg 5#5) 0x0000000000000038#64)) (.reg 2#5)),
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

noncomputable def sym : T.SSt := (T.run iEnSetup T.init).getD T.init

end AeadNoLeaksK9Kern.EnSetupSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.FinCChain
/-! Generated by `gen.py`: segment `FinC`, function offsets 0xefc to 0xf34 of
`chacha20_poly1305_seal` (text offsets 0x3ebc to 0x3ef4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.FinCRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinC`
(function offsets 0xefc to 0xf34 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.FinCSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.FinCSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5CChain
/-! Generated by `gen.py`: segment `I5C`, function offsets 0x3bc to 0x3c4 of
`chacha20_poly1305_seal` (text offsets 0x337c to 0x3384). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5C : List (BitVec 32) := [0xaa0003e3#32, 0xf104005f#32]
noncomputable def iI5C : List Instr :=
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x100#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5CRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5C`
(function offsets 0x3bc to 0x3c4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5CSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.reg 0#5),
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
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x100#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iI5C T.init).getD T.init

end AeadNoLeaksK9Kern.I5CSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5EChain
/-! Generated by `gen.py`: segment `I5E`, function offsets 0x428 to 0x434 of
`chacha20_poly1305_seal` (text offsets 0x33e8 to 0x33f4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5E : List (BitVec 32) := [0xd1040042#32, 0xd2800086#32, 0xd28000c7#32]
noncomputable def iI5E : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x100#12 false) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x0004#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0006#16 0) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5E`
(function offsets 0x428 to 0x434 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5ESeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.sub (.reg 2#5) (.lit ((0x100#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.lit (((0x0004#16).zeroExtend 64) <<< 0)),
  (.lit (((0x0006#16).zeroExtend 64) <<< 0)),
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

noncomputable def sym : T.SSt := (T.run iI5E T.init).getD T.init

end AeadNoLeaksK9Kern.I5ESeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5FChain
/-! Generated by `gen.py`: segment `I5F`, function offsets 0x2d0 to 0x3b8 of
`chacha20_poly1305_seal` (text offsets 0x3290 to 0x3378). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5F : List (BitVec 32) := [0x4eb985ef#32, 0xd280008b#32, 0x4e040d74#32, 0x4eb48739#32, 0x4e813814#32, 0x4e817815#32, 0x4e833856#32, 0x4e837857#32, 0x4ed63a80#32, 0x4ed67a81#32, 0x4ed73aa2#32, 0x4ed77aa3#32, 0x4e8638b4#32, 0x4e8678b5#32, 0x4e8838f6#32, 0x4e8878f7#32, 0x4ed63a85#32, 0x4ed67a86#32, 0x4ed73aa7#32, 0x4ed77aa8#32, 0x4e8b3954#32, 0x4e8b7955#32, 0x4e8d3996#32, 0x4e8d7997#32, 0x4ed63a8a#32, 0x4ed67a8b#32, 0x4ed73aac#32, 0x4ed77aad#32, 0x4e9039f4#32, 0x4e9079f5#32, 0x4e923a36#32, 0x4e927a37#32, 0x4ed63a8f#32, 0x4ed67a90#32, 0x4ed73ab1#32, 0x4ed77ab2#32, 0x4eb88484#32, 0x4ebc8529#32, 0x4e3b1c84#32, 0x4eb88400#32, 0x4ebc84a5#32, 0x4ebd854a#32, 0x4ebe85ef#32, 0x4eb88421#32, 0x4ebc84c6#32, 0x4ebd856b#32, 0x4ebe8610#32, 0x4eb88442#32, 0x4ebc84e7#32, 0x4ebd858c#32, 0x4ebe8631#32, 0x4eb88463#32, 0x4ebc8508#32, 0x4ebd85ad#32, 0x4ebe8652#32, 0x4e083c90#32, 0x4e183c91#32, 0x4ea91d3b#32]
noncomputable def iI5F : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0b#5) 0x0004#16 0) ::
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
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x1b#5 0x03#5 0x04#5 0x04#5) ::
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
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x04#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x04#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x03#5 0x09#5 0x1b#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5F`
(function offsets 0x2d0 to 0x3b8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5FSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

noncomputable def V : List T.E := [(.add4s (.zip 64 false (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)),
  (.and (.add4s (.v 4#5) (.v 24#5)) (.v 27#5)),
  (.add4s (.zip 64 false (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)),
  (.add4s (.v 9#5) (.v 28#5)),
  (.add4s (.zip 64 false (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 true (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 false (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.add4s (.zip 64 true (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)),
  (.v 14#5),
  (.add4s (.zip 64 false (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 true (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 false (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.add4s (.zip 64 true (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)),
  (.v 19#5),
  (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)),
  (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)),
  (.zip 32 false (.v 17#5) (.v 18#5)),
  (.zip 32 true (.v 17#5) (.v 18#5)),
  (.v 24#5),
  (.add4s (.v 25#5) (.dup4s (.lit (((0x0004#16).zeroExtend 64) <<< 0)))),
  (.v 26#5),
  (.add4s (.v 9#5) (.v 28#5)),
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
  (.lit (((0x0004#16).zeroExtend 64) <<< 0)),
  (.reg 12#5),
  (.reg 13#5),
  (.reg 14#5),
  (.reg 15#5),
  (.lane 64 0 (.and (.add4s (.v 4#5) (.v 24#5)) (.v 27#5))),
  (.lane 64 1 (.and (.add4s (.v 4#5) (.v 24#5)) (.v 27#5))),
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

noncomputable def sym : T.SSt := (T.run iI5F T.init).getD T.init

end AeadNoLeaksK9Kern.I5FSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M1Chain
/-! Generated by `gen.py`: segment `I5M1`, function offsets 0x54 to 0x58 of
`chacha20_poly1305_seal` (text offsets 0x3014 to 0x3018). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5M1 : List (BitVec 32) := [0x4eb81f04#32]
noncomputable def iI5M1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x04#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M1`
(function offsets 0x54 to 0x58 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5M1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5M1 T.init).getD T.init

end AeadNoLeaksK9Kern.I5M1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M2Chain
/-! Generated by `gen.py`: segment `I5M2`, function offsets 0x5c to 0x60 of
`chacha20_poly1305_seal` (text offsets 0x301c to 0x3020). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5M2 : List (BitVec 32) := [0x4ebc1f89#32]
noncomputable def iI5M2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x09#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M2`
(function offsets 0x5c to 0x60 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5M2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5M2 T.init).getD T.init

end AeadNoLeaksK9Kern.I5M2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M3Chain
/-! Generated by `gen.py`: segment `I5M3`, function offsets 0x64 to 0x68 of
`chacha20_poly1305_seal` (text offsets 0x3024 to 0x3028). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5M3 : List (BitVec 32) := [0x4ebd1fae#32]
noncomputable def iI5M3 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0e#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M3`
(function offsets 0x64 to 0x68 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5M3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5M3 T.init).getD T.init

end AeadNoLeaksK9Kern.I5M3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5StChain
/-! Generated by `gen.py`: segment `I5St`, function offsets 0x6c to 0x80 of
`chacha20_poly1305_seal` (text offsets 0x302c to 0x3040). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5St : List (BitVec 32) := [0x4eb985ef#32, 0x4ebe1fd3#32, 0xd10080a5#32, 0xd2800146#32, 0xd503201f#32]
noncomputable def iI5St : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x13#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x000a#16 0) ::
  (Arm64.Instr.nop) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5StRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5St`
(function offsets 0x6c to 0x80 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5StSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.v 30#5),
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
  (.sub (.reg 5#5) (.lit ((0x020#12).zeroExtend 64))),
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

noncomputable def sym : T.SSt := (T.run iI5St T.init).getD T.init

end AeadNoLeaksK9Kern.I5StSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5SubChain
/-! Generated by `gen.py`: segment `I5Sub`, function offsets 0x2c8 to 0x2cc of
`chacha20_poly1305_seal` (text offsets 0x3288 to 0x328c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5Sub : List (BitVec 32) := [0xf10004c6#32]
noncomputable def iI5Sub : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5SubRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5Sub`
(function offsets 0x2c8 to 0x2cc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5SubSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5Sub T.init).getD T.init

end AeadNoLeaksK9Kern.I5SubSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W0Chain
/-! Generated by `gen.py`: segment `I5W0`, function offsets 0x3c8 to 0x3e0 of
`chacha20_poly1305_seal` (text offsets 0x3388 to 0x33a0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5W0 : List (BitVec 32) := [0x4cdf2034#32, 0x6e201e94#32, 0x6e251eb5#32, 0x6e2a1ed6#32, 0x6e2f1ef7#32, 0x4c9f2014#32]
noncomputable def iI5W0 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0f#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W0`
(function offsets 0x3c8 to 0x3e0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5W0Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5W0 T.init).getD T.init

end AeadNoLeaksK9Kern.I5W0Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W1Chain
/-! Generated by `gen.py`: segment `I5W1`, function offsets 0x3e0 to 0x3f8 of
`chacha20_poly1305_seal` (text offsets 0x33a0 to 0x33b8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5W1 : List (BitVec 32) := [0x4cdf2034#32, 0x6e211e94#32, 0x6e261eb5#32, 0x6e2b1ed6#32, 0x6e301ef7#32, 0x4c9f2014#32]
noncomputable def iI5W1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W1`
(function offsets 0x3e0 to 0x3f8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5W1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5W1 T.init).getD T.init

end AeadNoLeaksK9Kern.I5W1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W2Chain
/-! Generated by `gen.py`: segment `I5W2`, function offsets 0x3f8 to 0x410 of
`chacha20_poly1305_seal` (text offsets 0x33b8 to 0x33d0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5W2 : List (BitVec 32) := [0x4cdf2034#32, 0x6e221e94#32, 0x6e271eb5#32, 0x6e2c1ed6#32, 0x6e311ef7#32, 0x4c9f2014#32]
noncomputable def iI5W2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W2`
(function offsets 0x3f8 to 0x410 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5W2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5W2 T.init).getD T.init

end AeadNoLeaksK9Kern.I5W2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W3Chain
/-! Generated by `gen.py`: segment `I5W3`, function offsets 0x410 to 0x428 of
`chacha20_poly1305_seal` (text offsets 0x33d0 to 0x33e8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wI5W3 : List (BitVec 32) := [0x4cdf2034#32, 0x6e231e94#32, 0x6e281eb5#32, 0x6e2d1ed6#32, 0x6e321ef7#32, 0x4c9f2014#32]
noncomputable def iI5W3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W3`
(function offsets 0x410 to 0x428 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.I5W3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iI5W3 T.init).getD T.init

end AeadNoLeaksK9Kern.I5W3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128FChain
/-! Generated by `gen.py`: segment `Ks128F`, function offsets 0x112c to 0x116c of
`chacha20_poly1305_seal` (text offsets 0x40ec to 0x412c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs128F : List (BitVec 32) := [0x4eb88400#32, 0x4eb88421#32, 0x4eb88442#32, 0x4ebc84a5#32, 0x4ebc84c6#32, 0x4ebc84e7#32, 0x4ebd854a#32, 0x4ebd856b#32, 0x4eb987de#32, 0x4ebe85ef#32, 0x4eb987de#32, 0x4ebe8610#32, 0x4e3b1c42#32, 0x4e083c50#32, 0x4e183c51#32, 0x4ea71cfb#32]
noncomputable def iKs128F : List Instr :=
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128F`
(function offsets 0x112c to 0x116c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks128FSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs128F T.init).getD T.init

end AeadNoLeaksK9Kern.Ks128FSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128RChain
/-! Generated by `gen.py`: segment `Ks128R`, function offsets 0xf8c to 0x1128 of
`chacha20_poly1305_seal` (text offsets 0x3f4c to 0x40e8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs128R : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0520a5#32, 0x6e0620c6#32, 0x6e0720e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f61ef#32, 0x6e106210#32, 0x6e116231#32, 0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e0560a5#32, 0x6e0660c6#32, 0x6e0760e7#32, 0x6e0a414a#32, 0x6e0b416b#32, 0x6e0c418c#32, 0x6e0f21ef#32, 0x6e102210#32, 0x6e112231#32, 0xf10004c6#32]
noncomputable def iKs128R : List Instr :=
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128R`
(function offsets 0xf8c to 0x1128 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `Ks128RSeg.P<k>` (`iKs128RP<k>`, function offsets 0xf8c, 0x1034, 0x1100); `Ks128RSeg.runI_parts` composes them.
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

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

/-- Part 1 of `Ks128R`: function offsets 0xf8c to 0x1034. -/
noncomputable def iKs128RP1 : List Instr :=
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

/-- Part 2 of `Ks128R`: function offsets 0x1034 to 0x1100. -/
noncomputable def iKs128RP2 : List Instr :=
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

/-- Part 3 of `Ks128R`: function offsets 0x1100 to 0x1128. -/
noncomputable def iKs128RP3 : List Instr :=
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

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.Ks128RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs128RP1 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks128RSeg.P1

namespace AeadNoLeaksK9Kern.Ks128RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs128RP2 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks128RSeg.P2

namespace AeadNoLeaksK9Kern.Ks128RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs128RP3 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks128RSeg.P3
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128aChain
/-! Generated by `gen.py`: segment `Ks128a`, function offsets 0xf4c to 0xf8c of
`chacha20_poly1305_seal` (text offsets 0x3f0c to 0x3f4c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs128a : List (BitVec 32) := [0x6e391f39#32, 0xd280002b#32, 0x4e041d79#32, 0x4eb81f00#32, 0x4eb81f01#32, 0x4eb81f02#32, 0x4ebc1f85#32, 0x4ebc1f86#32, 0x4ebc1f87#32, 0x4ebd1faa#32, 0x4ebd1fab#32, 0x4ebd1fac#32, 0x4ebe1fd1#32, 0x4eb9862f#32, 0x4eb985f0#32, 0xd2800146#32]
noncomputable def iKs128a : List Instr :=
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128aRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128a`
(function offsets 0xf4c to 0xf8c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks128aSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs128a T.init).getD T.init

end AeadNoLeaksK9Kern.Ks128aSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16AChain
/-! Generated by `gen.py`: segment `Ks16A`, function offsets 0xc50 to 0xc64 of
`chacha20_poly1305_seal` (text offsets 0x3c10 to 0x3c24). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16A : List (BitVec 32) := [0x6e341e94#32, 0x6e351eb5#32, 0x6e205a96#32, 0xaa0203e6#32, 0x8b020021#32]
noncomputable def iKs16A : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x05#5 0x14#5 0x16#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16ARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16A`
(function offsets 0xc50 to 0xc64 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16ASeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.addr (.reg 1#5) (.reg 2#5)),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 2#5),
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

noncomputable def sym : T.SSt := (T.run iKs16A T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16ASeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16BChain
/-! Generated by `gen.py`: segment `Ks16B`, function offsets 0xc68 to 0xc84 of
`chacha20_poly1305_seal` (text offsets 0x3c28 to 0x3c44). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16B : List (BitVec 32) := [0xd2800207#32, 0xcb0200e7#32, 0xeb07009f#32, 0x9a87b087#32, 0xaa0703ec#32, 0x8b070063#32, 0xcb070084#32]
noncomputable def iKs16B : List Instr :=
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0010#16 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16BRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16B`
(function offsets 0xc68 to 0xc84 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16BSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.addr (.reg 3#5) (.csel .LT (.reg 4#5) (.not (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))) (.lit true) (.reg 4#5) (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5)))),
  (.sub (.reg 4#5) (.csel .LT (.reg 4#5) (.not (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))) (.lit true) (.reg 4#5) (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5)))),
  (.reg 5#5),
  (.reg 6#5),
  (.csel .LT (.reg 4#5) (.not (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))) (.lit true) (.reg 4#5) (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.reg 11#5),
  (.csel .LT (.reg 4#5) (.not (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))) (.lit true) (.reg 4#5) (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))),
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
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 4#5), (.not (.sub (.lit (((0x0010#16).zeroExtend 64) <<< 0)) (.reg 2#5))), (.lit true))

noncomputable def sym : T.SSt := (T.run iKs16B T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16BSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16CChain
/-! Generated by `gen.py`: segment `Ks16C`, function offsets 0xc98 to 0xc9c of
`chacha20_poly1305_seal` (text offsets 0x3c58 to 0x3c5c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16C : List (BitVec 32) := [0x8b0c0063#32]
noncomputable def iKs16C : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16CRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16C`
(function offsets 0xc98 to 0xc9c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16CSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.addr (.reg 3#5) (.reg 12#5)),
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

noncomputable def sym : T.SSt := (T.run iKs16C T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16CSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16DChain
/-! Generated by `gen.py`: segment `Ks16D`, function offsets 0xcb4 to 0xcc0 of
`chacha20_poly1305_seal` (text offsets 0x3c74 to 0x3c80). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16D : List (BitVec 32) := [0x4e351c00#32, 0x6e201e94#32, 0x4eb41e95#32]
noncomputable def iKs16D : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x15#5 0x03#5 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x15#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16DRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16D`
(function offsets 0xcb4 to 0xcc0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16DSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

noncomputable def V : List T.E := [(.and (.v 0#5) (.v 21#5)),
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
  (.xor (.v 20#5) (.and (.v 0#5) (.v 21#5))),
  (.xor (.v 20#5) (.and (.v 0#5) (.v 21#5))),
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

noncomputable def sym : T.SSt := (T.run iKs16D T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16DSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16EChain
/-! Generated by `gen.py`: segment `Ks16E`, function offsets 0xcd4 to 0xce8 of
`chacha20_poly1305_seal` (text offsets 0x3c94 to 0x3ca8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16E : List (BitVec 32) := [0x4e083eab#32, 0x4e183eac#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iKs16E : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x15#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x15#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16E`
(function offsets 0xcd4 to 0xce8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16ESeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs16E T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16ESeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L1Chain
/-! Generated by `gen.py`: segment `Ks16L1`, function offsets 0xc84 to 0xc94 of
`chacha20_poly1305_seal` (text offsets 0x3c44 to 0x3c54). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16L1 : List (BitVec 32) := [0x6e147a94#32, 0x385ffc6b#32, 0x4e011d74#32, 0xf10004e7#32]
noncomputable def iKs16L1 : List Instr :=
  (Arm64.Instr.simdExt true 0x14#5 0xf#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.gpr 0x03#5) 0xffffffffffffffff#64)) ::
  (Arm64.Instr.simdInsDup true false 0x01#5 0x3#4 0x0b#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16L1`
(function offsets 0xc84 to 0xc94 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16L1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.insX 8 0 (.ldb .init (.add (.reg 3#5) 0xffffffffffffffff#64)) (.ext16 (.v 20#5) (.v 20#5) 15)),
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
  (.add (.reg 3#5) 0xffffffffffffffff#64),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.sub (.reg 7#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.ldb .init (.add (.reg 3#5) 0xffffffffffffffff#64)),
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

noncomputable def sym : T.SSt := (T.run iKs16L1 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16L1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L2Chain
/-! Generated by `gen.py`: segment `Ks16L2`, function offsets 0xc9c to 0xcb0 of
`chacha20_poly1305_seal` (text offsets 0x3c5c to 0x3c70). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16L2 : List (BitVec 32) := [0x6e147a94#32, 0x385ffc2b#32, 0x4e011d74#32, 0x6e157ad5#32, 0xf1000442#32]
noncomputable def iKs16L2 : List Instr :=
  (Arm64.Instr.simdExt true 0x14#5 0xf#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.gpr 0x01#5) 0xffffffffffffffff#64)) ::
  (Arm64.Instr.simdInsDup true false 0x01#5 0x3#4 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x15#5 0xf#4 0x16#5 0x15#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16L2`
(function offsets 0xc9c to 0xcb0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16L2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.insX 8 0 (.ldb .init (.add (.reg 1#5) 0xffffffffffffffff#64)) (.ext16 (.v 20#5) (.v 20#5) 15)),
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
  (.add (.reg 1#5) 0xffffffffffffffff#64),
  (.sub (.reg 2#5) (.lit ((0x001#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.reg 8#5),
  (.reg 9#5),
  (.reg 10#5),
  (.ldb .init (.add (.reg 1#5) 0xffffffffffffffff#64)),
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

noncomputable def sym : T.SSt := (T.run iKs16L2 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16L2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L3Chain
/-! Generated by `gen.py`: segment `Ks16L3`, function offsets 0xcc0 to 0xcd0 of
`chacha20_poly1305_seal` (text offsets 0x3c80 to 0x3c90). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wKs16L3 : List (BitVec 32) := [0xe013e8b#32, 0x3800140b#32, 0x6e140a94#32, 0xf10004c6#32]
noncomputable def iKs16L3 : List Instr :=
  (Arm64.Instr.simdInsDup false false 0x01#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000001#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x1#4 0x14#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks16L3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks16L3`
(function offsets 0xcc0 to 0xcd0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.Ks16L3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iKs16L3 T.init).getD T.init

end AeadNoLeaksK9Kern.Ks16L3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainCmpChain
/-! Generated by `gen.py`: segment `MainCmp`, function offsets 0x8bc to 0x8c0 of
`chacha20_poly1305_seal` (text offsets 0x387c to 0x3880). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainCmp : List (BitVec 32) := [0xf105005f#32]
noncomputable def iMainCmp : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x140#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainCmpRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainCmp`
(function offsets 0x8bc to 0x8c0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainCmpSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 2#5), (.not (.lit ((0x140#12).zeroExtend 64))), (.lit true))

noncomputable def sym : T.SSt := (T.run iMainCmp T.init).getD T.init

end AeadNoLeaksK9Kern.MainCmpSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainFFChain
/-! Generated by `gen.py`: segment `MainFF`, function offsets 0x7c8 to 0x8bc of
`chacha20_poly1305_seal` (text offsets 0x3788 to 0x387c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainFFRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainFF`
(function offsets 0x7c8 to 0x8bc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainFFSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainFFSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM1Chain
/-! Generated by `gen.py`: segment `MainM1`, function offsets 0x440 to 0x444 of
`chacha20_poly1305_seal` (text offsets 0x3400 to 0x3404). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM1 : List (BitVec 32) := [0x4eb81f04#32]
noncomputable def iMainM1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x04#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM1`
(function offsets 0x440 to 0x444 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainM1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainM1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM2Chain
/-! Generated by `gen.py`: segment `MainM2`, function offsets 0x448 to 0x44c of
`chacha20_poly1305_seal` (text offsets 0x3408 to 0x340c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM2 : List (BitVec 32) := [0x4ebc1f89#32]
noncomputable def iMainM2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x09#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM2`
(function offsets 0x448 to 0x44c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainM2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainM2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM3Chain
/-! Generated by `gen.py`: segment `MainM3`, function offsets 0x450 to 0x454 of
`chacha20_poly1305_seal` (text offsets 0x3410 to 0x3414). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainM3 : List (BitVec 32) := [0x4ebd1fae#32]
noncomputable def iMainM3 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0e#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainM3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainM3`
(function offsets 0x450 to 0x454 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainM3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainM3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPAChain
/-! Generated by `gen.py`: segment `MainPA`, function offsets 0x5a4 to 0x5b4 of
`chacha20_poly1305_seal` (text offsets 0x3564 to 0x3574). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainPA : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iMainPA : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainPA`
(function offsets 0x5a4 to 0x5b4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainPASeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainPA T.init).getD T.init

end AeadNoLeaksK9Kern.MainPASeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPBChain
/-! Generated by `gen.py`: segment `MainPB`, function offsets 0x748 to 0x758 of
`chacha20_poly1305_seal` (text offsets 0x3708 to 0x3718). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainPB : List (BitVec 32) := [0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iMainPB : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPBRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainPB`
(function offsets 0x748 to 0x758 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainPBSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainPB T.init).getD T.init

end AeadNoLeaksK9Kern.MainPBSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainStChain
/-! Generated by `gen.py`: segment `MainSt`, function offsets 0x458 to 0x480 of
`chacha20_poly1305_seal` (text offsets 0x3418 to 0x3440). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainSt : List (BitVec 32) := [0x4eb985ef#32, 0x4ebe1fd3#32, 0x6e341e94#32, 0x6e205a95#32, 0x6eb58735#32, 0x6e1462b4#32, 0x4eb48673#32, 0xd10080a5#32, 0xd503201f#32, 0xd503201f#32]
noncomputable def iMainSt : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x05#5 0x14#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x15#5 0x10#5 0x19#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x14#5 0xc#4 0x15#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x10#5 0x13#5 0x13#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.nop) ::
  (Arm64.Instr.nop) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainStRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainSt`
(function offsets 0x458 to 0x480 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainStSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainStSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV1Chain
/-! Generated by `gen.py`: segment `MainV1`, function offsets 0x480 to 0x5a4 of
`chacha20_poly1305_seal` (text offsets 0x3440 to 0x3564). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainV1 : List (BitVec 32) := [0x4ea58400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea98484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a52#32, 0x6e600a73#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1ca5#32, 0x6e2b1cc6#32, 0x6e2c1ce7#32, 0x6e2d1d08#32, 0x6e2e1d29#32, 0x6f2c04b4#32, 0x6f2c54b4#32, 0x6f2c04c5#32, 0x6f2c54c5#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c0528#32, 0x6f2c5528#32, 0x4eb48400#32, 0x4ea58421#32, 0x4ea68442#32, 0x4ea78463#32, 0x4ea88484#32, 0x6e201def#32, 0x6e211e10#32, 0x6e221e31#32, 0x6e231e52#32, 0x6e241e73#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0252#32, 0x4e1a0273#32, 0x4eaf854a#32, 0x4eb0856b#32, 0x4eb1858c#32, 0x4eb285ad#32, 0x4eb385ce#32, 0x6e2a1e94#32, 0x6e2b1ca5#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2e1d08#32, 0x6f270509#32, 0x6f275509#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f2704a6#32, 0x6f2754a6#32, 0x6f270685#32, 0x6f275685#32, 0x6e092129#32, 0x6e0e41ce#32, 0x6e136273#32]
noncomputable def iMainV1 : List Instr :=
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
  (Arm64.Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV1`
(function offsets 0x480 to 0x5a4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV1Seg.P<k>` (`iMainV1P<k>`, function offsets 0x480, 0x598); `MainV1Seg.runI_parts` composes them.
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

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

/-- Part 1 of `MainV1`: function offsets 0x480 to 0x598. -/
noncomputable def iMainV1P1 : List Instr :=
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

/-- Part 2 of `MainV1`: function offsets 0x598 to 0x5a4. -/
noncomputable def iMainV1P2 : List Instr :=
  (Arm64.Instr.simdExt true 0x09#5 0x4#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5) :: []

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV1Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainV1P1 T.init).getD T.init

end AeadNoLeaksK9Kern.MainV1Seg.P1

namespace AeadNoLeaksK9Kern.MainV1Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainV1P2 T.init).getD T.init

end AeadNoLeaksK9Kern.MainV1Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV2Chain
/-! Generated by `gen.py`: segment `MainV2`, function offsets 0x61c to 0x740 of
`chacha20_poly1305_seal` (text offsets 0x35dc to 0x3700). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainV2 : List (BitVec 32) := [0x4ea68400#32, 0x4ea78421#32, 0x4ea88442#32, 0x4ea58463#32, 0x4ea98484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x6e600a52#32, 0x6e6009ef#32, 0x6e600a10#32, 0x6e600a31#32, 0x6e600a73#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1cc6#32, 0x6e2d1ce7#32, 0x6e2a1d08#32, 0x6e2b1ca5#32, 0x6e2e1d29#32, 0x6f2c04d4#32, 0x6f2c54d4#32, 0x6f2c04e6#32, 0x6f2c54e6#32, 0x6f2c0507#32, 0x6f2c5507#32, 0x6f2c04a8#32, 0x6f2c54a8#32, 0x6f2c0525#32, 0x6f2c5525#32, 0x4eb48400#32, 0x4ea68421#32, 0x4ea78442#32, 0x4ea88463#32, 0x4ea58484#32, 0x6e201e52#32, 0x6e211def#32, 0x6e221e10#32, 0x6e231e31#32, 0x6e241e73#32, 0x4e1a0252#32, 0x4e1a01ef#32, 0x4e1a0210#32, 0x4e1a0231#32, 0x4e1a0273#32, 0x4eb2858c#32, 0x4eaf85ad#32, 0x4eb0854a#32, 0x4eb1856b#32, 0x4eb385ce#32, 0x6e2c1e94#32, 0x6e2d1cc6#32, 0x6e2a1ce7#32, 0x6e2b1d08#32, 0x6e2e1ca5#32, 0x6f2704a9#32, 0x6f2754a9#32, 0x6f270505#32, 0x6f275505#32, 0x6f2704e8#32, 0x6f2754e8#32, 0x6f2704c7#32, 0x6f2754c7#32, 0x6f270686#32, 0x6f275686#32, 0x6e096129#32, 0x6e0e41ce#32, 0x6e132273#32]
noncomputable def iMainV2 : List Instr :=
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
  (Arm64.Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV2`
(function offsets 0x61c to 0x740 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV2Seg.P<k>` (`iMainV2P<k>`, function offsets 0x61c, 0x734); `MainV2Seg.runI_parts` composes them.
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

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

/-- Part 1 of `MainV2`: function offsets 0x61c to 0x734. -/
noncomputable def iMainV2P1 : List Instr :=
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

/-- Part 2 of `MainV2`: function offsets 0x734 to 0x740. -/
noncomputable def iMainV2P2 : List Instr :=
  (Arm64.Instr.simdExt true 0x09#5 0xc#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5) :: []

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV2Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainV2P1 T.init).getD T.init

end AeadNoLeaksK9Kern.MainV2Seg.P1

namespace AeadNoLeaksK9Kern.MainV2Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainV2P2 T.init).getD T.init

end AeadNoLeaksK9Kern.MainV2Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW0Chain
/-! Generated by `gen.py`: segment `MainW0`, function offsets 0x8c4 to 0x8dc of
`chacha20_poly1305_seal` (text offsets 0x3884 to 0x389c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW0`
(function offsets 0x8c4 to 0x8dc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainW0Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainW0Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW1Chain
/-! Generated by `gen.py`: segment `MainW1`, function offsets 0x8dc to 0x8f4 of
`chacha20_poly1305_seal` (text offsets 0x389c to 0x38b4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW1`
(function offsets 0x8dc to 0x8f4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainW1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainW1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW2Chain
/-! Generated by `gen.py`: segment `MainW2`, function offsets 0x8f4 to 0x90c of
`chacha20_poly1305_seal` (text offsets 0x38b4 to 0x38cc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW2`
(function offsets 0x8f4 to 0x90c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainW2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainW2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW3Chain
/-! Generated by `gen.py`: segment `MainW3`, function offsets 0x90c to 0x924 of
`chacha20_poly1305_seal` (text offsets 0x38cc to 0x38e4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW3`
(function offsets 0x90c to 0x924 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainW3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainW3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW4Chain
/-! Generated by `gen.py`: segment `MainW4`, function offsets 0x924 to 0x93c of
`chacha20_poly1305_seal` (text offsets 0x38e4 to 0x38fc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainW4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW4`
(function offsets 0x924 to 0x93c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainW4Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainW4Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainWEChain
/-! Generated by `gen.py`: segment `MainWE`, function offsets 0x93c to 0x948 of
`chacha20_poly1305_seal` (text offsets 0x38fc to 0x3908). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainWE : List (BitVec 32) := [0xd1050042#32, 0xd2800006#32, 0xd2800147#32]
noncomputable def iMainWE : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x140#12 false) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x0000#16 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x000a#16 0) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainWERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainWE`
(function offsets 0x93c to 0x948 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainWESeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.sub (.reg 2#5) (.lit ((0x140#12).zeroExtend 64))),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.lit (((0x0000#16).zeroExtend 64) <<< 0)),
  (.lit (((0x000a#16).zeroExtend 64) <<< 0)),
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

noncomputable def sym : T.SSt := (T.run iMainWE T.init).getD T.init

end AeadNoLeaksK9Kern.MainWESeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX6Chain
/-! Generated by `gen.py`: segment `MainX6`, function offsets 0x740 to 0x744 of
`chacha20_poly1305_seal` (text offsets 0x3700 to 0x3704). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainX6 : List (BitVec 32) := [0xf10004c6#32]
noncomputable def iMainX6 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX6Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainX6`
(function offsets 0x740 to 0x744 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainX6Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

end AeadNoLeaksK9Kern.MainX6Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX7Chain
/-! Generated by `gen.py`: segment `MainX7`, function offsets 0x7c0 to 0x7c4 of
`chacha20_poly1305_seal` (text offsets 0x3780 to 0x3784). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wMainX7 : List (BitVec 32) := [0xf10004e7#32]
noncomputable def iMainX7 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX7Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainX7`
(function offsets 0x7c0 to 0x7c4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.MainX7Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iMainX7 T.init).getD T.init

end AeadNoLeaksK9Kern.MainX7Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64aChain
/-! Generated by `gen.py`: segment `T64a`, function offsets 0xba4 to 0xbac of
`chacha20_poly1305_seal` (text offsets 0x3b64 to 0x3b6c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64a : List (BitVec 32) := [0xa94310a3#32, 0xf100405f#32]
noncomputable def iT64a : List Instr :=
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x05#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64aRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64a`
(function offsets 0xba4 to 0xbac of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.T64aSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.ld .init (.add (.reg 5#5) 0x0000000000000030#64)),
  (.ld .init (.add (.add (.reg 5#5) 0x0000000000000030#64) 8#64)),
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

noncomputable def sym : T.SSt := (T.run iT64a T.init).getD T.init

end AeadNoLeaksK9Kern.T64aSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64bChain
/-! Generated by `gen.py`: segment `T64b`, function offsets 0xbb0 to 0xbcc of
`chacha20_poly1305_seal` (text offsets 0x3b70 to 0x3b8c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64b : List (BitVec 32) := [0x4cdf7034#32, 0x6e201e94#32, 0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iT64b : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x14#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64bRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64b`
(function offsets 0xbb0 to 0xbcc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.T64bSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.add (.reg 1#5) 16#64),
  (.reg 2#5),
  (.reg 3#5),
  (.reg 4#5),
  (.reg 5#5),
  (.reg 6#5),
  (.reg 7#5),
  (.adc (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.carry (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.carry (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false)))),
  (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))),
  (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))),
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
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))), (.carry (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false)))

noncomputable def sym : T.SSt := (T.run iT64b T.init).getD T.init

end AeadNoLeaksK9Kern.T64bSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64cChain
/-! Generated by `gen.py`: segment `T64c`, function offsets 0xc34 to 0xc48 of
`chacha20_poly1305_seal` (text offsets 0x3bf4 to 0x3c08). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wT64c : List (BitVec 32) := [0x4c9f7014#32, 0xd1004042#32, 0x4ea51ca0#32, 0x4eaa1d45#32, 0x4eaf1dea#32]
noncomputable def iT64c : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0a#5 0x03#5 0x0a#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0f#5 0x03#5 0x0f#5 0x0a#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64cRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64c`
(function offsets 0xc34 to 0xc48 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.T64cSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
noncomputable def X : List T.A := [(.add (.reg 0#5) 16#64),
  (.reg 1#5),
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
noncomputable def Mm : T.M := (.w128 .init (.reg 0#5) (.v 20#5))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iT64c T.init).getD T.init

end AeadNoLeaksK9Kern.T64cSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLaChain
/-! Generated by `gen.py`: segment `TLa`, function offsets 0x94c to 0x950 of
`chacha20_poly1305_seal` (text offsets 0x390c to 0x3910). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLa : List (BitVec 32) := [0xf101005f#32]
noncomputable def iTLa : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLaRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLa`
(function offsets 0x94c to 0x950 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLaSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iTLa T.init).getD T.init

end AeadNoLeaksK9Kern.TLaSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLbChain
/-! Generated by `gen.py`: segment `TLb`, function offsets 0x954 to 0x968 of
`chacha20_poly1305_seal` (text offsets 0x3914 to 0x3928). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLb : List (BitVec 32) := [0x4cdf2034#32, 0x6e201e94#32, 0x6e251eb5#32, 0x6e2a1ed6#32, 0x6e2f1ef7#32]
noncomputable def iTLb : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x15#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0f#5 0x03#5 0x17#5 0x17#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLbRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLb`
(function offsets 0x954 to 0x968 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLbSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
noncomputable def X : List T.A := [(.reg 0#5),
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
noncomputable def Mm : T.M := .init
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iTLb T.init).getD T.init

end AeadNoLeaksK9Kern.TLbSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLfChain
/-! Generated by `gen.py`: segment `TLf`, function offsets 0xb58 to 0xba0 of
`chacha20_poly1305_seal` (text offsets 0x3b18 to 0x3b60). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLf : List (BitVec 32) := [0x4c9f2014#32, 0xd1010042#32, 0x4ea11c20#32, 0x4ea61cc5#32, 0x4eab1d6a#32, 0x4eb01e0f#32, 0x4ea21c41#32, 0x4ea71ce6#32, 0x4eac1d8b#32, 0x4eb11e30#32, 0x4ea31c62#32, 0x4ea81d07#32, 0x4ead1dac#32, 0x4eb21e51#32, 0x4ea41c83#32, 0x4ea91d28#32, 0x4eae1dcd#32, 0x4eb31e72#32]
noncomputable def iTLf : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0b#5 0x03#5 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x10#5 0x03#5 0x10#5 0x0f#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x07#5 0x03#5 0x07#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0c#5 0x03#5 0x0c#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x11#5 0x03#5 0x11#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x08#5 0x03#5 0x08#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0d#5 0x03#5 0x0d#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x03#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x09#5 0x03#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x0e#5 0x03#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x13#5 0x03#5 0x13#5 0x12#5) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLfRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLf`
(function offsets 0xb58 to 0xba0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLfSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

noncomputable def V : List T.E := [(.v 1#5),
  (.v 2#5),
  (.v 3#5),
  (.v 4#5),
  (.v 4#5),
  (.v 6#5),
  (.v 7#5),
  (.v 8#5),
  (.v 9#5),
  (.v 9#5),
  (.v 11#5),
  (.v 12#5),
  (.v 13#5),
  (.v 14#5),
  (.v 14#5),
  (.v 16#5),
  (.v 17#5),
  (.v 18#5),
  (.v 19#5),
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
noncomputable def Mm : T.M := (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.v 20#5)) (.add (.reg 0#5) 16#64) (.v 21#5)) (.add (.reg 0#5) 32#64) (.v 22#5)) (.add (.reg 0#5) 48#64) (.v 23#5))
noncomputable def F : Option (T.A × T.A × T.C) := none

noncomputable def sym : T.SSt := (T.run iTLf T.init).getD T.init

end AeadNoLeaksK9Kern.TLfSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp0Chain
/-! Generated by `gen.py`: segment `TLp0`, function offsets 0x968 to 0x97c of
`chacha20_poly1305_seal` (text offsets 0x3928 to 0x393c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLp0 : List (BitVec 32) := [0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iTLp0 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x14#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x14#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLp0`
(function offsets 0x968 to 0x97c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLp0Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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
  (.adc (.reg 8#5) (.lane 64 0 (.v 20#5)) (.lit false)),
  (.adc (.reg 9#5) (.lane 64 1 (.v 20#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 20#5)) (.lit false))),
  (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 20#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 20#5)) (.lit false)))),
  (.lane 64 0 (.v 20#5)),
  (.lane 64 1 (.v 20#5)),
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
noncomputable def F : Option (T.A × T.A × T.C) := some ((.reg 9#5), (.lane 64 1 (.v 20#5)), (.carry (.reg 8#5) (.lane 64 0 (.v 20#5)) (.lit false)))

noncomputable def sym : T.SSt := (T.run iTLp0 T.init).getD T.init

end AeadNoLeaksK9Kern.TLp0Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp1Chain
/-! Generated by `gen.py`: segment `TLp1`, function offsets 0x9e4 to 0x9f8 of
`chacha20_poly1305_seal` (text offsets 0x39a4 to 0x39b8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLp1 : List (BitVec 32) := [0x4e083eab#32, 0x4e183eac#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iTLp1 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x15#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x15#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLp1`
(function offsets 0x9e4 to 0x9f8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLp1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iTLp1 T.init).getD T.init

end AeadNoLeaksK9Kern.TLp1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp2Chain
/-! Generated by `gen.py`: segment `TLp2`, function offsets 0xa60 to 0xa74 of
`chacha20_poly1305_seal` (text offsets 0x3a20 to 0x3a34). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLp2 : List (BitVec 32) := [0x4e083ecb#32, 0x4e183ecc#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iTLp2 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x16#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x16#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLp2`
(function offsets 0xa60 to 0xa74 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLp2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iTLp2 T.init).getD T.init

end AeadNoLeaksK9Kern.TLp2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp3Chain
/-! Generated by `gen.py`: segment `TLp3`, function offsets 0xadc to 0xaf0 of
`chacha20_poly1305_seal` (text offsets 0x3a9c to 0x3ab0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

noncomputable def wTLp3 : List (BitVec 32) := [0x4e083eeb#32, 0x4e183eec#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32]
noncomputable def iTLp3 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x17#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x17#5 0x0c#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5)) :: []

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.TLp3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `TLp3`
(function offsets 0xadc to 0xaf0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK9Kern.TLp3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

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

noncomputable def sym : T.SSt := (T.run iTLp3 T.init).getD T.init

end AeadNoLeaksK9Kern.TLp3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.HxOk
/-! # The extra-ciphertext loop of the seal kernel (`0xd50–0xe7c`)

From `HxInv` at `0xd50`: `cbz x4` to finalize; the loop at `0xd54` hashes whole 16-byte blocks of
the extra ciphertext (`ld1 {v20.16b}, [x3], #16`, `polyBlk` at `0xd60`, `x4 -= 16`); the last partial
block is gathered into `v20` byte by byte from its end (`0xdf0–0xe00`) and hashed as a full block
(`polyBlk` at `0xe04`), which is `pad16`; then finalize (`KFin`). Memory is only read. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## A loaded block -/

/-! ## What the code keeps -/

/-- The facts every state of this code keeps (on the components of an `mkS` state). -/
structure Base (c : Ctx) (s0 : State) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (m : Memory) : Prop where
  run : s0.status = .Running
  cl : c.p.CodeLoaded m
  sp : sp = c.sp1
  x5 : r 5#5 = c.data
  x15 : r 15#5 = 1#64
  cs : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → r k = c.s0.regs.regs k
  v31 : v 31#5 = lenV c
  key : keyR r = c.rN
  k16 : (r 16#5).toNat < 2 ^ 60
  k17 : (r 17#5).toNat < 2 ^ 60
  v27 : v 27#5 = BitVec.ofNat 128 c.sN
  mem : m ⊨ c.memK c.n

/-- Registers `x3`, `x4`, `x8`–`x14` may change. -/
noncomputable def KeepH (r r' : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, i ≠ 3#5 → i ≠ 4#5 → (i.toNat < 8 ∨ 14 < i.toNat) → r' i = r i

/-- The target of the hashing: the whole stream with its padding. -/
noncomputable abbrev tgt (c : Ctx) : Nat := accumulate c.rN 0 (c.adP ++ (c.st ++ pad16 c.st)) % p1305

/-! ## The byte loop (`0xdf0–0xe00`) -/

section run
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- What the byte loop leaves at `0xe04`. -/
noncomputable def BDone (pl : Placement) (s0 : State) (sp : BitVec 64) (m : Memory) (w : List (BitVec 8))
    (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (s : State) : Prop :=
  ∃ r' ps' v', s = mkS s0 (At pl 0xe04) r' sp ps' m v' ∧
    (∀ i, i ≠ 3#5 → i ≠ 4#5 → i ≠ 11#5 → r' i = r i) ∧ (v' 20#5).toNat = leBytesToNum w ∧
    ∀ i, i ≠ 20#5 → v' i = v i

end run

/-! ## The last partial block (`0xde8–0xe7c`) and the loop -/

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainRound
/-! # The seal main loop's double round on five blocks (offsets 0x480–0x5a4 and 0x61c–0x740)

The column half `MainV1` and the diagonal half `MainV2` (a Poly1305 block runs between them, on
general registers only): the four vertical blocks get `vdbl`, the horizontal fifth block `dblH`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Kern ChachaPolyBoringssl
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

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainMath
/-! # Seal main loop: the ChaCha20 states of the five blocks, row vectors, keystream slots

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainInvs
/-! # Seal main loop: the states inside one pass

`Core c k s`: what holds throughout a pass from `0x434` (the registers and memory of `MainInv` that
the pass keeps). `RInv`: the rounds loop head `0x480` after `d` double rounds and `h` Poly1305 blocks
of the pass; `x6 = e6` (signed), `x7 = e7`; `RAr`: the loop-count arithmetic. `XInv`: the loop exit
`0x7c8`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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
  v27 : s.vregs.regs 27#5 = BitVec.ofNat 128 c.sN
  v28 : s.vregs.regs 28#5 = keyV1 c
  v29 : s.vregs.regs 29#5 = keyV2 c
  v30 : s.vregs.regs 30#5 = ctrV c
  mem : s.mem ⊨ c.memK k

/-- The general registers a pass keeps. -/
noncomputable def KX (i : BitVec 5) : Prop := i.toNat ≤ 2 ∨ i.toNat = 5 ∨ 15 ≤ i.toNat

/-- Remaining double rounds at the loop head with `x6 = e6`, `x7 = e7`. -/
noncomputable def Bod (e6 : Int) (e7 : Nat) : Nat := if 0 ≤ e6 then e6.toNat + e7 else e7

/-- The loop-count arithmetic: `H` blocks in the pass (16 or 20), `d` rounds and `h` blocks done. -/
noncomputable def RAr (c : Ctx) (k H d h : Nat) (e6 : Int) (e7 : Nat) : Prop :=
  16 * H ≤ k ∧ k < c.n ∧ 1 ≤ e7 ∧ 0 ≤ e6 + d ∧ e6 + d ≤ 4 ∧ d + Bod e6 e7 = 10 ∧ h + Bod e6 e7 + e7 = H

/-- The four vertical blocks and the horizontal block of the pass at `k`. -/
noncomputable def cols0 (c : Ctx) (k : Nat) : List (BitVec 128) :=
  cols (stB c (1 + k / 64)) (stB c (2 + k / 64)) (stB c (3 + k / 64)) (stB c (4 + k / 64))
noncomputable def rows0 (c : Ctx) (k : Nat) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 := rows (stB c (5 + k / 64))

/-- `0x480`: `d` double rounds and `h` blocks done. -/
structure RInv (c : Ctx) (k H d h : Nat) (e6 : Int) (e7 : Nat) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x480
  x3 : s.regs.regs 3#5 = c.g.io.out + BitVec.ofNat 64 (k - 16 * H + 16 * h)
  x6 : s.regs.regs 6#5 = BitVec.ofInt 64 e6
  x7 : s.regs.regs 7#5 = BitVec.ofNat 64 e7
  vl : vlist s = Nat.iterate vdbl d (cols0 c k)
  hr : hrow s = Nat.iterate dblH d (rows0 c k)
  acc : TB.AccOk c (c.ct.take (k - 16 * H + 16 * h)) s.regs.regs

/-- `0x7c8`: ten double rounds done, the written ciphertext hashed. -/
structure XInv (c : Ctx) (k : Nat) (s : State) : Prop where
  core : Core c k s
  pc : s.pc = c.pcAt 0x7c8
  x3 : s.regs.regs 3#5 = c.g.io.out + BitVec.ofNat 64 k
  vl : vlist s = Nat.iterate vdbl 10 (cols0 c k)
  hr : hrow s = Nat.iterate dblH 10 (rows0 c k)
  acc : TB.AccOk c (c.ct.take k) s.regs.regs

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainWrite
/-! # Seal main loop: one 64-byte write (`ld1 {v20-v23}, [x1], #64`; xor with slot `j`;
`st1 {v20-v23}, [x0], #64`)

`WInv c k j r s`: before the `j`-th write of the pass at `k` (reference state `r` after `b.le`):
`x0, x1` at byte `k + 64 j`, the ciphertext written up to there, the other registers as in `r`,
`v0–v19` as in `r`. `wstep` takes one write segment (given by its generated equations) to `j + 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainEnd
/-! # Seal main loop: the end of a pass (`0x7c8–0x948`)

From the loop exit `XInv c k`: the feed-forward (`MainFF`) puts blocks `1 + k/64 … 5 + k/64` in the
slots; `cmp x2, #320; b.le 0x94c` goes to the 64-byte loop with `TailInv c k 5`; otherwise five
64-byte writes (`MainW0`–`MainW4`), `sub x2, #320; mov x6, #0; mov x7, #10` (`MainWE`) and
`b 0x434` reach `MainInv c (k + 320) false`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The general registers the end of a pass keeps. -/
noncomputable def KE (i : BitVec 5) : Prop :=
  i.toNat ≠ 0 ∧ i.toNat ≠ 1 ∧ i.toNat ≠ 2 ∧ i.toNat ≠ 6 ∧ i.toNat ≠ 7 ∧ i.toNat ≠ 11

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5End
/-! # More than 128 bytes: after the cmp at `0x3c0` (`0x3c4–0x430`)

From the state after `mov x3, x0; cmp x2, #256`: `b.le 0x94c` (`TailInv c 0 4`) or four writes and
`MainInv c 256 true`. The rest of this comment describes the whole path (`Init5Ok`).


The initial states of blocks 1–4 (vertical) and 0 (horizontal) (`Init5Setup`), ten double rounds
(`Init5Loop`), the feed-forward and the Poly1305 key (`I5F`, `Init5FF`), `bl .Lpoly_hash_ad_internal`
(`hashAd_call`, memory plumbing `Q128.pre_call`), `mov x3, x0; cmp x2, #256` (`I5C`); `b.le 0x94c`
goes to the 64-byte loop with `TailInv c 0 4`; otherwise four 64-byte writes (`I5W0`–`I5W3`,
`ML.wstep`), `sub x2, #256; mov x6, #4; mov x7, #6` (`I5E`) and the fall-through into `0x434` give
`MainInv c 256 true`.

`PreInv` does not state `x11` (the constants' address, set at `0x18`); the theorem takes it as
`extra_x11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The general registers the path from `0x50` to the cmp at `0x3c0` keeps. -/
noncomputable def KP (i : BitVec 5) : Prop :=
  i.toNat ∉ hashAdWrites ∧ i.toNat ≠ 30 ∧ i.toNat ≠ 6 ∧ i.toNat ≠ 11 ∧ i.toNat ≠ 16 ∧ i.toNat ≠ 17

end AeadNoLeaksK9S.I5
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainBlk
/-! # Seal main loop: one Poly1305 block of the written ciphertext

`ldp x11, x12, [x3], #16; adds x8, x8, x11; adcs x9, x9, x12; adc x10, x10, x15` (segments
`MainPA` at `0x5a4`, `MainPB` at `0x748`), then `poly_mul` (at `0x5b4`, `0x758`). The block is read
back from the output buffer, where the first `k` ciphertext bytes are written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The general registers a Poly1305 block keeps (besides `x3`). -/
noncomputable def KP (i : BitVec 5) : Prop := i.toNat < 8 ∨ 14 < i.toNat

/-- The state between Poly1305 blocks: `x3` at byte `p` of the ciphertext, `p` bytes hashed. -/
structure Mid (c : Ctx) (k p : Nat) (s : State) : Prop where
  core : Core c k s
  x3 : s.regs.regs 3#5 = c.g.io.out + BitVec.ofNat 64 p
  acc : TB.AccOk c (c.ct.take p) s.regs.regs

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Round
/-! # The ≤128-byte path's double round on three horizontal blocks (offsets `0xf8c–0x1128`)

Block A = rows `v0, v5, v10, v15`, B = `v1, v6, v11, v16`, C = `v2, v7, v12, v17`; one pass of the
generated segment `Ks128R` is `dblH` on each. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The rows of the block whose first row is `v_j`. -/
noncomputable def rowsJ (s : State) (j : Nat) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (s.vregs.regs (BitVec.ofNat 5 j), s.vregs.regs (BitVec.ofNat 5 (5 + j)),
    s.vregs.regs (BitVec.ofNat 5 (10 + j)), s.vregs.regs (BitVec.ofNat 5 (15 + j)))

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Math
/-! # Seal ≤128-byte path: block states, row vectors, keystream slots, the Poly1305 key

The first part is copied from the main-loop prover's `MainMath.lean` (namespace `ML`), into this
module's own namespace so that the two proofs do not depend on each other. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T16Lib
/-! # Helpers for the last partial block of the seal kernel (`0xc4c–0xd4c`)

Byte lanes of `ext #15` (rotate up), `ins b[0]`, `ext #1` (rotate down), `and`, `umov w, b[0]`,
`ldrb` as byte lists (copied from the open kernel's `T16Math`), the gather step, the masked
keystream, the last ciphertext bytes, branch fetches and conditions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.S16

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Byte lanes -/

/-! ## The gather step and the mask -/

/-! ## The keystream and the last ciphertext bytes -/

/-- The 16 keystream bytes from byte `k` on, as `v0` holds them. -/
noncomputable def ks (c : Ctx) (k : Nat) : List (BitVec 8) := ((c.kb (1 + k / 64)).drop (k % 64)).take 16

/-- `tt`: the number of extra-ciphertext bytes completing the last partial block. -/
noncomputable def tt (c : Ctx) (k : Nat) : Nat := min (16 - (c.n - k)) c.g.ex.length

/-- The block hashed: the last ciphertext bytes, `tt` extra-ciphertext bytes, zeros. -/
noncomputable def blk (c : Ctx) (k : Nat) : List (BitVec 8) :=
  c.ct.drop k ++ c.g.ex.take (16 - (c.n - k)) ++
    List.replicate (16 - (c.n - k) - min (16 - (c.n - k)) c.g.ex.length) 0#8

/-- The gathered bytes (`v20` after the input loop): input bytes `[k, n)`, `tt` bytes of `ex`. -/
noncomputable def Z (c : Ctx) (k : Nat) : List (BitVec 8) := c.g.io.x.drop k ++ c.g.ex.take (tt c k)

/-! ## Branches and conditions -/

/-! ## Frame facts -/

end AeadNoLeaksK9S.S16
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Loop
/-! # The ≤128-byte path's rounds loop (`0xf8c–0x1128`, `b.hi 0xf8c`)

Ten passes of `Ks128R` (a double round on each of the three horizontal blocks and
`subs x6, x6, #1`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The loop head `0xf8c` (`o = 0xf8c`, `d < 10`) or its exit `0x112c` (`d = 10`) after `d` double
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
  r0 : rowsJ s 0 = rows (rounds d (stB c 1))
  r1 : rowsJ s 1 = rows (rounds d (stB c 2))
  r2 : rowsJ s 2 = rows (rounds d (stB c 0))

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5Loop
/-! # The >128-byte set-up path: the rounds loop (`0x80–0x2cc`, `b.hi 0x80`)

Ten passes of `Init5` (one double round on the four vertical blocks 1–4 and on the horizontal
block 0; the same instructions as the main loop's `MainV1 ++ MainV2`) and `subs x6, x6, #1`
(`I5Sub`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)
open AeadNoLeaksK9S.ML (vlist hrow stB )

/-- The loop head `0x80` (`o = 0x80`, `d < 10`) or its exit `0x2d0` (`d = 10`) after `d` double
rounds; everything but `x6`, the flags and `v0–v20` as in `s1`. -/
structure LInv (c : Ctx) (s1 : State) (o d : Nat) (s : State) : Prop where
  run : s.status = .Running
  cl : c.p.CodeLoaded s.mem
  pc : s.pc = c.pcAt o
  sp : s.sp = s1.sp
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (10 - d)
  xk : ∀ i : BitVec 5, i ≠ 6#5 → s.regs.regs i = s1.regs.regs i
  vk : ∀ i : BitVec 5, 21 ≤ i.toNat → s.vregs.regs i = s1.vregs.regs i
  mem : s.mem = s1.mem
  vl : vlist s = cols (rounds d (stB c 1)) (rounds d (stB c 2)) (rounds d (stB c 3)) (rounds d (stB c 4))
  hr : hrow s = rows (rounds d (stB c 0))

end AeadNoLeaksK9S.I5
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainSetup
/-! # Seal main loop: the pass set-up (`0x434–0x480`)

`adrp x11, .rodata; add x11, x11, :lo12:.rodata`, the four `ld4r` (sigma words from the constants,
key words from `data`, counter-0 word and nonce words from `data + 32`), the moves `v4 = v24`,
`v9 = v28`, `v14 = v29`, the vertical counters `v15 += v25`, `v19 = v30 + (v25[3] + 1, 0, 0, 0)`,
`sub x5, x5, #32`: the loop head with the initial states of blocks `1 + k/64 … 5 + k/64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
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

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128FF
/-! # The ≤128-byte path: rows after the set-up, the feed-forward, the Poly1305 key

`Ks128a` (`0xf4c–0xf88`): blocks A, B, C start as the states of blocks 1, 2, 0. `Ks128F`
(`0x112c–0x1168`): the initial rows added back give keystream blocks 1 and 2 in slots 0 and 1, the
first row of block 0 clamped into `x16, x17`, its second row (`s`) into `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The clamp mask. -/
noncomputable abbrev Mk : BitVec 128 := 0x0ffffffc0ffffffc0ffffffc0fffffff#128

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T16Fin
/-! # The last partial block of the seal kernel, second half (`0xcb4–0xd4c`)

`and v0, v0, v21` (keystream masked to the `r = n - k` input bytes), `eor v20, v20, v0`,
`mov v21, v20` (segment `Ks16D`); the store loop `0xcc0–0xcd0` (`umov w11, v20.b[0]; strb w11,
[x0], #1; ext v20, #1; subs x6`, segment `Ks16L3`); then `v21` hashed as one full block
(`Ks16E` and `poly_mul` at `0xce8`), falling into `0xd50` (`HxInv c tt`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.S16

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- What holds throughout `0xc4c–0xd4c` once `k < n`. -/
structure Com (c : Ctx) (k : Nat) (s : State) : Prop where
  fix : Fix c s
  k16 : k % 16 = 0
  k_lt : k < c.n
  lt : c.n - k < 16
  poly : Poly c (c.ct.take k) s

/-! ## The hash of the block and the jump into `0xd50` -/

/-- At `0xcd4`: all `n` bytes stored, `v21` the block. -/
structure IF (c : Ctx) (k : Nat) (s : State) : Prop where
  com : Com c k s
  pc : s.pc = c.pcAt 0xcd4
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 (tt c k)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - tt c k)
  v21 : vbytes (s.vregs.regs 21#5) = blk c k
  mem : s.mem ⊨ c.memK c.n

/-! ## The store loop (`0xcc0–0xcd0`) -/

/-- `0xcc0` after `i` of the last `r = n - k` bytes stored. -/
structure I3 (c : Ctx) (k i : Nat) (s : State) : Prop where
  com : Com c k s
  pc : s.pc = c.pcAt 0xcc0
  i_lt : i < c.n - k
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 (k + i)
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k - i)
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 (tt c k)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - tt c k)
  v20 : (vbytes (s.vregs.regs 20#5)).take (c.n - k - i) = c.ct.drop (k + i)
  v21 : vbytes (s.vregs.regs 21#5) = blk c k
  mem : s.mem ⊨ c.memK (k + i)

/-! ## Mask, xor, copy (`0xcb4–0xcbc`) -/

/-- At `0xcb4`: the `r` input bytes and `tt` extra-ciphertext bytes gathered in `v20`, the mask
of `r` bytes in `v21`. -/
structure ID (c : Ctx) (k : Nat) (s : State) : Prop where
  com : Com c k s
  pc : s.pc = c.pcAt 0xcb4
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 (tt c k)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - tt c k)
  v0 : vbytes (s.vregs.regs 0#5) = ks c k
  v20 : vbytes (s.vregs.regs 20#5) = Z c k ++ List.replicate (16 - (c.n - k + tt c k)) 0#8
  v21 : vbytes (s.vregs.regs 21#5) = List.replicate (c.n - k) 0xff#8 ++ List.replicate (16 - (c.n - k)) 0#8
  mem : s.mem ⊨ c.memK k

end AeadNoLeaksK9S.S16
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T16Ok
/-! # The last partial block of the seal kernel (`0xc4c–0xd4c`)

`cbz x2, 0xd50` (nothing left: `HxInv c 0`); else `v20 = v21 = 0`, `v22 = ~0`, `x6 = r = n - k`,
`x1 += r` (`Ks16A`); `cbz x4` (no extra ciphertext); else `tt = min (16 - r) |ex|` extra-ciphertext
bytes are gathered into `v20` from the end (`Ks16B`, loop `Ks16L1`, `x3 += tt` in `Ks16C`); then the
`r` input bytes, from the end, while the mask `v21` grows (loop `Ks16L2`); then `T16Fin`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.S16

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The extra-ciphertext bytes of the block. -/
noncomputable def Y (c : Ctx) (k : Nat) : List (BitVec 8) := c.g.ex.take (tt c k)

/-! ## The input loop (`0xc9c–0xcb0`) -/

/-- `0xc9c` with `i` input bytes left to gather. -/
structure I2 (c : Ctx) (k i : Nat) (s : State) : Prop where
  com : Com c k s
  pc : s.pc = c.pcAt 0xc9c
  i1 : 1 ≤ i
  i_le : i ≤ c.n - k
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 (k + i)
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 i
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k)
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 (tt c k)
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - tt c k)
  v0 : vbytes (s.vregs.regs 0#5) = ks c k
  v20 : vbytes (s.vregs.regs 20#5) = (Z c k).drop i ++ List.replicate (16 - ((Z c k).length - i)) 0#8
  v21 : vbytes (s.vregs.regs 21#5) =
    List.replicate (c.n - k - i) 0xff#8 ++ List.replicate (16 - (c.n - k - i)) 0#8
  v22 : s.vregs.regs 22#5 = ~~~0#128
  mem : s.mem ⊨ c.memK k

/-! ## The extra-ciphertext loop (`0xc84–0xc94`) and `x3 += tt` (`0xc98`) -/

/-- `0xc84` with `j` extra-ciphertext bytes left to gather. -/
structure I1 (c : Ctx) (k j : Nat) (s : State) : Prop where
  com : Com c k s
  pc : s.pc = c.pcAt 0xc84
  j1 : 1 ≤ j
  j_le : j ≤ tt c k
  x0 : s.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k
  x1 : s.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 c.n
  x2 : s.regs.regs 2#5 = BitVec.ofNat 64 (c.n - k)
  x6 : s.regs.regs 6#5 = BitVec.ofNat 64 (c.n - k)
  x12 : s.regs.regs 12#5 = BitVec.ofNat 64 (tt c k)
  x3 : s.regs.regs 3#5 = c.g.exPtr + BitVec.ofNat 64 j
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 (c.g.ex.length - tt c k)
  x7 : s.regs.regs 7#5 = BitVec.ofNat 64 j
  v0 : vbytes (s.vregs.regs 0#5) = ks c k
  v20 : vbytes (s.vregs.regs 20#5) = (Y c k).drop j ++ List.replicate (16 - ((Y c k).length - j)) 0#8
  v21 : s.vregs.regs 21#5 = 0#128
  v22 : s.vregs.regs 22#5 = ~~~0#128
  mem : s.mem ⊨ c.memK k

/-! ## The entry (`0xc4c–0xc80`) -/

end AeadNoLeaksK9S.S16
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailOk
/-! # The 64-byte loop of the seal kernel (`0x94c–0xba0`)

`cmp x2, #64; b.lt 0xba4` (segment `TLa` and the branch), then one block of 64 bytes:
`ld1 {v20-v23}, [x1], #64` and the xor with slot 0 (`TLb`), four Poly1305 blocks (`TLp0`–`TLp3`:
`umov x11, x12` and `poly_add`, each followed by `poly_mul`), `st1 {v20-v23}, [x0], #64;
sub x2, x2, #64` and the slot shift (`TLf`), `b 0x94c`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace Tail

/-- The registers every piece of the loop body keeps: `x5`, `x15`, `x16–x30`. -/
noncomputable def SG (i : BitVec 5) : Prop := i.toNat = 5 ∨ i.toNat = 15 ∨ 16 ≤ i.toNat

end Tail

end AeadNoLeaksK9S
end



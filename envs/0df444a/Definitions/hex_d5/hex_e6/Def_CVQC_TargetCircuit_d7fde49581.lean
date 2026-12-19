-- Prove2me | Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
-- name    : CVQC_TargetCircuit_d7fde49581
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:21:14.66328+00:00
-- url     : https://prove2.me/theorems/d5e64faf-8158-56dc-8c0a-294abb0df480
-- title:
--   Target Read Pad Tape
-- statement:
--   - **Target Read Pad Tape.** Each logical gate's local pad equivalence consumes a consecutive physical reply block. Concatenating these blocks places every consumed pad at its original absolute native clock.
--   - **Target Hadamard Clear Step.** The under-pad H preparation uses the original logical frame correction, so its accepted surviving clear row is ready for the next compiled instruction.
--   - **Target Native Pauli Path.** Extract only the verifier's packet from the complete original reply. All bytes stay in the physical response operator.
--   - **Target Hadamard Loaded Input Chart.** Join the two original H resource endpoints and the entire incoming live data bank, using their literal physical preparation addresses.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetReadPadTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetReadPadTape.lean), [Lem_QSampVerif_ProtocolTargetHadamardClearStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHadamardClearStep.lean), [Lem_QSampVerif_ProtocolTargetNativePauliPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativePauliPath.lean), [Lem_QSampVerif_ProtocolTargetHadamardLoadedInputChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHadamardLoadedInputChart.lean), [Lem_QSampVerif_ProtocolTargetGateBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGateBasis.lean), [Lem_QSampVerif_ProtocolTargetGatePadOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGatePadOperators.lean), [Lem_QSampVerif_ProtocolTargetCCZOpenedPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZOpenedPads.lean), [Lem_QSampVerif_ProtocolTargetCCZBoundaryTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZBoundaryTape.lean), [Lem_QSampVerif_ProtocolTargetCCZContinuedPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZContinuedPads.lean), [Lem_QSampVerif_ProtocolTargetGatePadState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGatePadState.lean), [Lem_QSampVerif_ProtocolTargetOriginalBornTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalBornTape.lean), [Lem_QSampVerif_ProtocolTargetCCZBornPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZBornPath.lean), [Lem_QSampVerif_ProtocolTargetCCZStrictMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZStrictMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetReadPadTape.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_1c.hex_96.Def_CVQC_TargetCircuit_2b8f8c9846
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_be.hex_63.Def_CVQC_TargetCircuit_3e7c6d6bbd
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_8e.hex_4b.Def_CVQC_Authentication_b90d056b27
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
import Definitions.hex_41.hex_8f.Def_CVQC_Authentication_b07e5253ce


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate1_RoundWordPad (m : ℕ → ℕ) (k : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (m k) × NativeFixedTranscript.NativeMeasuredWord (m k)

private def cvqcPrivate1_splitFutureUseMasks := NativeFixedTranscript.splitFutureUseMasks

private theorem cvqcPrivate1_nativeReadPasses_lengthCast {n k a b : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (e : a = b) (p : FutureUseMasks m k a) :
    R.passes k b ((Equiv.cast (congrArg (FutureUseMasks m k) e)) p) ↔ R.passes k a p := by
  cases e
  rfl

private theorem cvqcPrivate1_nativeReadPasses_startCast {n k j h : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (e : k = j) (p : FutureUseMasks m k h) :
    R.passes j h ((Equiv.cast (congrArg (fun r => FutureUseMasks m r h) e)) p) ↔ R.passes k h p := by
  cases e
  rfl

private theorem cvqcPrivate1_nativeReadPasses_split {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (k a b : ℕ) (p : FutureUseMasks m k (a+b)) :
    R.passes k (a+b) p ↔ R.passes k a (cvqcPrivate1_splitFutureUseMasks m k a b p).1 ∧
      R.passes (k+a) b (cvqcPrivate1_splitFutureUseMasks m k a b p).2 := by
  induction a generalizing k with
  | zero =>
    change R.passes k (0+b) p ↔ True ∧
      R.passes k b ((Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p)
    rw [true_and]
    exact (cvqcPrivate1_nativeReadPasses_lengthCast R (Nat.zero_add b) p).symm
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := cvqcPrivate1_splitFutureUseMasks m (k+1) a b t.2
    refine (cvqcPrivate1_nativeReadPasses_lengthCast R length p).symm.trans ?_
    change (R.select k (R.raw k)+t.1.1 ∈ R.accept k ∧ R.passes (k+1) (a+b) t.2) ↔
      (R.select k (R.raw k)+t.1.1 ∈ R.accept k ∧ R.passes (k+1) a tail.1) ∧
      R.passes (k+(a+1)) b ((Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2)
    rw [ih (k+1) t.2,cvqcPrivate1_nativeReadPasses_startCast R start tail.2]
    exact and_assoc.symm

abbrev TargetRetiredPadSuffix (retired : ℕ → Type) : ℕ → ℕ → Type
  | _,0 => Unit
  | k,h+1 => retired k × TargetRetiredPadSuffix retired (k+1) h

/-- Each logical gate's local pad equivalence consumes a consecutive
physical reply block. Concatenating these blocks places every consumed
pad at its original absolute native clock. -/
private noncomputable def cvqcPrivate1_targetSpentPadReadEquiv {K : Type} (cut : ℕ → TargetGatePadCut K)
    (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃
      FutureUseMasks m (start k) (start (k+1) - start k) × retired k) (k h : ℕ) :
    targetSpentPadSuffix cut k h ≃
      FutureUseMasks m (start k) (start (k+h)-start k) × TargetRetiredPadSuffix retired k h := by
  induction h generalizing k with
  | zero =>
    let empty : Unit ≃ FutureUseMasks m (start k) 0 × Unit :=
      { toFun := fun _ => ((),()), invFun := fun _ => (),
        left_inv := fun () => rfl, right_inv := fun ((),()) => rfl }
    exact empty.trans
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)).prodCongr (Equiv.refl _))
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let join : (FutureUseMasks m (start k) a × FutureUseMasks m (start (k+1)) b) ≃
        FutureUseMasks m (start k) (a+b) :=
      ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail))).trans
        (cvqcPrivate1_splitFutureUseMasks m (start k) a b).symm
    let length := Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)
    exact (((localPad k).prodCongr (ih (k+1))).trans (Equiv.prodProdProdComm _ _ _ _)).trans
      ((join.trans length).prodCongr (Equiv.refl _))

/-- Test each consecutive block of spent pads in its original order. -/
def targetSpentPadSuffixPasses {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, (cut k).Spent → Prop) (k : ℕ) : (h : ℕ) → targetSpentPadSuffix cut k h → Prop
  | 0,_ => True
  | h+1,p => test k p.1 ∧ targetSpentPadSuffixPasses cut test (k+1) h p.2

/-- Carry the original live keys while testing each instruction's
actual current and freshly supplied packet keys. -/
def targetOriginalPadTapePasses {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, K → (cut k).Fresh → Prop) (k : ℕ) : (h : ℕ) → K × targetFreshPadSuffix cut k h → Prop
  | 0,_ => True
  | h+1,p =>
    let next := (cut k).reindex (p.1,p.2.1)
    test k p.1 p.2.1 ∧ targetOriginalPadTapePasses cut test (k+1) h (next.1,p.2.2)

/-- The complete spent-pad guard replays the actual evolving live keys
on the original fresh key tape. Fresh keys are consumed at their own
gate, before testing the next gate. -/
theorem targetSpentPadSuffixPasses_of_original {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, (cut k).Spent → Prop) (k h : ℕ) (p : K × targetFreshPadSuffix cut k h) :
    targetSpentPadSuffixPasses cut test k h ((targetOriginalPadTapeEquiv cut k h) p).2 ↔
      targetOriginalPadTapePasses cut (fun i old fresh => test i ((cut i).reindex (old,fresh)).2) k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    exact and_congr Iff.rfl (ih (k+1) (((cut k).reindex (p.1,p.2.1)).1,p.2.2))

private theorem cvqcPrivate1_targetSpentPadReadEquiv_passes {K : Type} {n : ℕ}
    (cut : ℕ → TargetGatePadCut K) (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃ FutureUseMasks m (start k) (start (k+1)-start k) × retired k)
    (R : NativePacketReadPath n m) (k h : ℕ) (p : targetSpentPadSuffix cut k h) :
    R.passes (start k) (start (k+h)-start k)
        (cvqcPrivate1_targetSpentPadReadEquiv cut m start hStart retired localPad k h p).1 ↔
      targetSpentPadSuffixPasses cut
        (fun j a => R.passes (start j) (start (j+1)-start j) (localPad j a).1) k h p := by
  induction h generalizing k with
  | zero =>
    change R.passes (start k) (start k-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)) ()) ↔ True
    exact cvqcPrivate1_nativeReadPasses_lengthCast R (Nat.sub_self (start k)).symm ()
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let head := (localPad k p.1).1
    let rest := (cvqcPrivate1_targetSpentPadReadEquiv cut m start hStart retired localPad (k+1) h p.2).1
    let aligned := (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail)) rest
    let joined := (cvqcPrivate1_splitFutureUseMasks m (start k) a b).symm (head,aligned)
    change R.passes (start k) (start (k+(h+1))-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)) joined) ↔ _
    refine (cvqcPrivate1_nativeReadPasses_lengthCast R hLen joined).trans ((cvqcPrivate1_nativeReadPasses_split R _ _ _ joined).trans ?_)
    rw [(cvqcPrivate1_splitFutureUseMasks m (start k) a b).apply_symm_apply, cvqcPrivate1_nativeReadPasses_startCast R hTail]
    exact and_congr Iff.rfl (ih (k+1) p.2)

/-- Width of the actual authenticated native read, indexed by the
literal original target schedule. -/
noncomputable def targetRoundPadWidth (v : ℕ) : Option TargetReadRound → ℕ
  | some (.hadamard _) => 1*(3*7^v+3*7^v)
  | some (.ccz _ s) => (nativeUseLayerGroup s).width v
  | some (.terminalZ _) => 3*7^v
  | none => 0

noncomputable def targetReadPadWidth (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : ℕ :=
  targetRoundPadWidth v (targetReadRounds lam C)[k]?

/-- Lower-track and unopened member keys remain in their original gate
blocks after the measured pads are moved into the native read tape. -/
def targetReadRetiredPads (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : Type :=
  match (compiledTargetWord lam C)[k]? with
  | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
  | _ => Unit

private def cvqcPrivate1_targetReadPadReindex {m : ℕ → ℕ} {k h : ℕ} (w : Fin h → ℕ)
    (hWidth : ∀ s : Fin h, w s = m (k+s)) :
    (∀ s : Fin h, NativeFixedTranscript.NativeMeasuredWord (w s) × NativeFixedTranscript.NativeMeasuredWord (w s)) ≃
      FutureUseMasks m k h :=
  (Equiv.piCongrRight fun s => Equiv.cast (congrArg (fun t => NativeFixedTranscript.NativeMeasuredWord t ×
    NativeFixedTranscript.NativeMeasuredWord t) (hWidth s))).trans (futureUseMasksEquiv m k h)

def targetCompiledPadReadStart (lam : ℕ) (C : TargetCircuit) (k : ℕ) : ℕ :=
  targetReadGateStart lam C (min k (compiledTargetWord lam C).length)

private theorem cvqcPrivate1_targetCompiledPadReadStart_mono (lam : ℕ) (C : TargetCircuit) :
    Monotone (targetCompiledPadReadStart lam C) := by
  intro a b h
  exact targetReadGateStart_mono lam C (min_le_min_right _ h)

private noncomputable def cvqcPrivate1_targetGateReadFromTable {m : ℕ → ℕ} {clock k count duration : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired) :
    Spent ≃ FutureUseMasks m k duration × Retired :=
  let time := (Equiv.cast (congrArg (fun j => FutureUseMasks m j count) hStart)).trans
    (Equiv.cast (congrArg (FutureUseMasks m k) hLength))
  table.trans (((cvqcPrivate1_targetReadPadReindex w hWidth).trans time).prodCongr (Equiv.refl _))

private theorem cvqcPrivate1_targetGateReadFromTable_passes {m : ℕ → ℕ} {clock k count duration n : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired)
    (R : NativePacketReadPath n m) (p : Spent) :
    let mask (i : Fin count) := (Equiv.cast (congrArg
      (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (hWidth i))) ((table p).1 i)
    R.passes k duration ((cvqcPrivate1_targetGateReadFromTable w hWidth hStart hLength table) p).1 ↔
      ∀ i : Fin count, R.select (clock+i.val) (R.raw (clock+i.val))+(mask i).1 ∈ R.accept (clock+i.val) := by
  intro mask
  let raw := futureUseMasksEquiv m clock count mask
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j count) hStart)) raw
  change R.passes k duration ((Equiv.cast (congrArg (FutureUseMasks m k) hLength)) atStart) ↔ _
  exact (cvqcPrivate1_nativeReadPasses_lengthCast R hLength atStart).trans
    ((cvqcPrivate1_nativeReadPasses_startCast R hStart raw).trans (R.passes_table clock count mask))

private theorem cvqcPrivate1_targetCompiledPadReadStart_at {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    targetReadGateStart lam C i.val = targetCompiledPadReadStart lam C i.val := by
  simp only [targetCompiledPadReadStart,Nat.min_eq_left i.isLt.le]

private theorem cvqcPrivate1_targetCompiledPadReadLength_at {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length =
      targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i.val := by
  rw [← cvqcPrivate1_targetCompiledPadReadStart_at i]
  have hNext : targetCompiledPadReadStart lam C (i.val+1) = targetReadGateStart lam C (i.val+1) := by
    simp only [targetCompiledPadReadStart,Nat.min_eq_left i.isLt]
  rw [hNext,targetReadGateStart_succ,Nat.add_sub_cancel_left]

private noncomputable def cvqcPrivate1_targetCompiledHadamardReadTable {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h wire) :
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      (Fin 1 → NativeMeasuredWord (1*(3*7^v+3*7^v)) × NativeMeasuredWord (1*(3*7^v+3*7^v))) ×
        targetReadRetiredPads v lam C i := by
  let hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)
  have hRet : targetReadRetiredPads v lam C i = Unit := by
    unfold targetReadRetiredPads
    rw [List.getElem?_eq_getElem i.isLt]
    change (match some ((compiledTargetWord lam C)[i]) with
      | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
      | _ => Unit) = _
    rw [hGate]
  let convert : (targetHadamardPadCut π wire (b.hadamard i)).Spent ≃
      (Fin 1 → NativeMeasuredWord (1*(3*7^v+3*7^v)) × NativeMeasuredWord (1*(3*7^v+3*7^v))) × Unit :=
    { toFun := fun p => (fun _ => p,())
      invFun := fun p => p.1 0
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨p,u⟩
        cases u
        exact Prod.ext (funext fun j => congrArg p (Subsingleton.elim 0 j)) rfl }
  exact (Equiv.cast hSpent).trans (convert.trans ((Equiv.refl _).prodCongr (Equiv.cast hRet.symm)))

private noncomputable def cvqcPrivate1_targetCompiledCCZReadTable {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) :
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      (∀ s : Fin 10, NativeMeasuredWord ((nativeUseLayerGroup s).width v) × NativeMeasuredWord ((nativeUseLayerGroup s).width v)) ×
        targetReadRetiredPads v lam C i := by
  let hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_ccz π split tracks b i op hGate)
  have hRet : targetReadRetiredPads v lam C i = (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v) := by
    unfold targetReadRetiredPads
    rw [List.getElem?_eq_getElem i.isLt]
    change (match some ((compiledTargetWord lam C)[i]) with
      | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
      | _ => Unit) = _
    rw [hGate]
  exact (Equiv.cast hSpent).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.cast hRet.symm)))

private theorem cvqcPrivate1_targetCompiledHadamardReadWidth {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (s : Fin 1) :
    1*(3*7^v+3*7^v) = targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) := by
  have hs : s.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ s.isLt)
  rw [hs,Nat.add_zero,targetReadPadWidth,targetReadRound_hadamard lam C i wire hGate,targetRoundPadWidth]

private theorem cvqcPrivate1_targetCompiledCCZReadWidth {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) (s : Fin 10) :
    (nativeUseLayerGroup s).width v = targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) := by
  rw [targetReadPadWidth,targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate,targetRoundPadWidth]

noncomputable def targetCompiledGateSpentReadEquivAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) :
    (g : RealInstr (ambientWidth C.n (targetTicketBits lam C))) → (compiledTargetWord lam C)[i] = g →
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetCompiledPadReadStart lam C i)
        (targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i) × targetReadRetiredPads v lam C i
  | .h wire,hGate =>
    let hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
    let length : 1 = targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i :=
      (by rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen; exact hLen)
    cvqcPrivate1_targetGateReadFromTable (fun _ => 1*(3*7^v+3*7^v)) (cvqcPrivate1_targetCompiledHadamardReadWidth i wire hGate)
      (cvqcPrivate1_targetCompiledPadReadStart_at i) length (cvqcPrivate1_targetCompiledHadamardReadTable π split tracks b i wire hGate)
  | .ccz a d e,hGate =>
    let hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
    let length : 10 = targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i :=
      (by rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen; exact hLen)
    cvqcPrivate1_targetGateReadFromTable (fun s => (nativeUseLayerGroup s).width v) (cvqcPrivate1_targetCompiledCCZReadWidth i ![a,d,e] hGate)
      (cvqcPrivate1_targetCompiledPadReadStart_at i) length (cvqcPrivate1_targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate)

noncomputable def targetCompiledGateSpentReadEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) :
    (targetCompiledGatePadCut π split tracks b k).Spent ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetCompiledPadReadStart lam C k)
        (targetCompiledPadReadStart lam C (k+1)-targetCompiledPadReadStart lam C k) × targetReadRetiredPads v lam C k := by
  by_cases hk : k < (compiledTargetWord lam C).length
  · exact targetCompiledGateSpentReadEquivAt π split tracks b ⟨k,hk⟩ (compiledTargetWord lam C)[k] rfl
  · have hRet : targetReadRetiredPads v lam C k = Unit := by
      unfold targetReadRetiredPads
      rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hk)]
    have hLen : targetCompiledPadReadStart lam C (k+1)-targetCompiledPadReadStart lam C k = 0 := by
      simp only [targetCompiledPadReadStart,Nat.min_eq_right (Nat.le_of_not_lt hk),
        Nat.min_eq_right ((Nat.le_of_not_lt hk).trans (Nat.le_succ _)),Nat.sub_self]
    rw [targetCompiledGatePadCut,dif_neg hk,hRet,hLen]
    exact {
      toFun := fun _ => ((),())
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun ((),()) => rfl }

/-- The global spent coordinate for one original instruction is its
literal read tape, followed by precisely the pads that survive the cut. -/
theorem targetCompiledGateSpentReadEquiv_on {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (g : RealInstr (ambientWidth C.n (targetTicketBits lam C))) (h : (compiledTargetWord lam C)[i] = g) :
    targetCompiledGateSpentReadEquiv π split tracks b i = targetCompiledGateSpentReadEquivAt π split tracks b i g h := by
  cases h
  rw [targetCompiledGateSpentReadEquiv,dif_pos i.isLt]
  cases i
  rfl

/-- After the original logical gates are reindexed, their spent-pad
coordinates flatten into the actual chronological native mask tape. -/
noncomputable def targetCompiledSpentPadReadEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let count := (compiledTargetWord lam C).length
    targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 count ≃
      FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadGateStart lam C count) ×
        TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 count := by
  intro count
  have hZero : targetCompiledPadReadStart lam C 0 = 0 := rfl
  have hEnd : targetCompiledPadReadStart lam C (0+count)-targetCompiledPadReadStart lam C 0 =
      targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero,Nat.zero_add]
    simp only [targetCompiledPadReadStart,count,Nat.min_self]
  let m := targetReadPadWidth v lam C
  let start := targetCompiledPadReadStart lam C
  let read := cvqcPrivate1_targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m
    start (cvqcPrivate1_targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) 0 count
  let align := (Equiv.cast (congrArg (fun k => FutureUseMasks m k (start (0+count)-start 0)) hZero)).trans
    (Equiv.cast (congrArg (FutureUseMasks m 0) hEnd))
  exact read.trans (align.prodCongr (Equiv.refl _))

/-- The untouched pads of each original cut, in the forward gate order
of the complete uniform equivalence. -/
noncomputable def targetCompiledSpentRetired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    ∀ k h, targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) k h →
      TargetRetiredPadSuffix (targetReadRetiredPads v lam C) k h
  | _,0,_ => ()
  | k,h+1,p => ((targetCompiledGateSpentReadEquiv π split tracks b k p.1).2,
      targetCompiledSpentRetired π split tracks b (k+1) h p.2)

private theorem cvqcPrivate1_targetSpentPadReadEquiv_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k h : ℕ)
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) k h) :
    let start := targetCompiledPadReadStart lam C
    let m := targetReadPadWidth v lam C
    (cvqcPrivate1_targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m start
      (cvqcPrivate1_targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
      (targetCompiledGateSpentReadEquiv π split tracks b) k h p).2 =
      targetCompiledSpentRetired π split tracks b k h p := by
  intro start m
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    apply Prod.ext
    · rfl
    · exact ih (k+1) p.2

theorem targetCompiledSpentPadReadEquiv_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C)
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    (targetCompiledSpentPadReadEquiv π split tracks b p).2 =
      targetCompiledSpentRetired π split tracks b 0 (compiledTargetWord lam C).length p :=
  cvqcPrivate1_targetSpentPadReadEquiv_retired π split tracks b 0 (compiledTargetWord lam C).length p

/-- The native decoder guard on one original instruction's spent
pad record. The read count is the size of its actual clock window. -/
def targetCompiledNativeGateGuard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (k : ℕ) (p : (targetCompiledGatePadCut π split tracks b k).Spent) : Prop :=
  let start := targetCompiledPadReadStart lam C
  R.passes (start k) (start (k+1)-start k) ((targetCompiledGateSpentReadEquiv π split tracks b k) p).1

/-- The Hadamard guard on the original tape tests its actual Bell mask
at its single scheduled cut. -/
theorem targetCompiledNativeGateGuard_hadamard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (p : (targetCompiledGatePadCut π split tracks b i).Spent) :
    let k := targetReadGateStart lam C i.val
    let measured := (Equiv.cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate))) p
    let mask : cvqcPrivate1_RoundWordPad (targetReadPadWidth v lam C) k :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm))) measured
    targetCompiledNativeGateGuard π split tracks b R i p ↔ R.select k (R.raw k)+mask.1 ∈ R.accept k := by
  intro k measured mask
  unfold targetCompiledNativeGateGuard
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.h wire) hGate]
  have hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen
  have h := cvqcPrivate1_targetGateReadFromTable_passes (fun _ => 1*(3*7^v+3*7^v)) (cvqcPrivate1_targetCompiledHadamardReadWidth i wire hGate)
    (cvqcPrivate1_targetCompiledPadReadStart_at i) hLen (cvqcPrivate1_targetCompiledHadamardReadTable π split tracks b i wire hGate) R p
  dsimp only at h
  refine h.trans ⟨fun ht => ht 0,?_⟩
  intro ht s
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  exact ht

/-- The CCZ guard on the original tape tests all ten measured masks
in the original marked group order. -/
theorem targetCompiledNativeGateGuard_ccz {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (i : Fin (compiledTargetWord lam C).length) (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent) :
    let k := targetReadGateStart lam C i.val
    let measured := (Equiv.cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate))) p
    let mask (s : Fin 10) : cvqcPrivate1_RoundWordPad (targetReadPadWidth v lam C) (k+s.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (cvqcPrivate1_targetCompiledCCZReadWidth i ![a,d,e] hGate s))) (measured.1.1 s)
    targetCompiledNativeGateGuard π split tracks b R i p ↔
      ∀ s : Fin 10, R.select (k+s.val) (R.raw (k+s.val))+ (mask s).1 ∈ R.accept (k+s.val) := by
  intro k measured mask
  unfold targetCompiledNativeGateGuard
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  have hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen
  exact cvqcPrivate1_targetGateReadFromTable_passes (fun s => (nativeUseLayerGroup s).width v) (cvqcPrivate1_targetCompiledCCZReadWidth i ![a,d,e] hGate)
    (cvqcPrivate1_targetCompiledPadReadStart_at i) hLen (cvqcPrivate1_targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate) R p

private theorem cvqcPrivate1_targetCompiledSpentPadReadEquiv_passes {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    R.passes 0 (targetReadGateStart lam C (compiledTargetWord lam C).length)
      (targetCompiledSpentPadReadEquiv π split tracks b p).1 ↔
      targetSpentPadSuffixPasses (targetCompiledGatePadCut π split tracks b)
        (targetCompiledNativeGateGuard π split tracks b R) 0 (compiledTargetWord lam C).length p := by
  let count := (compiledTargetWord lam C).length
  let m := targetReadPadWidth v lam C
  let start := targetCompiledPadReadStart lam C
  have hZero : start 0 = 0 := rfl
  have hEnd : start (0+count)-start 0 = targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero]
    simp only [start,targetCompiledPadReadStart,count,Nat.min_self,Nat.zero_add]
  let pad := (cvqcPrivate1_targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m start
    (cvqcPrivate1_targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
    (targetCompiledGateSpentReadEquiv π split tracks b) 0 count p).1
  let atZero := (Equiv.cast (congrArg (fun k => FutureUseMasks m k (start (0+count)-start 0)) hZero)) pad
  change R.passes 0 (targetReadGateStart lam C count) ((Equiv.cast (congrArg (FutureUseMasks m 0) hEnd)) atZero) ↔ _
  refine (cvqcPrivate1_nativeReadPasses_lengthCast R hEnd atZero).trans ((cvqcPrivate1_nativeReadPasses_startCast R hZero pad).trans ?_)
  exact cvqcPrivate1_targetSpentPadReadEquiv_passes (targetCompiledGatePadCut π split tracks b) m start
    (cvqcPrivate1_targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
    (targetCompiledGateSpentReadEquiv π split tracks b) R 0 count p

/-- The exact literal terminal report selector on the whole arbitrary
prover reply. The clipping bound is the original verifier bound. -/
def targetTerminalNativeSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) :
    NativeFixedTranscript.NativeMeasuredWord (3*7^v) :=
  useReportWord v (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)

theorem targetTerminalNativeSelector_accept {reports : ℕ} (v cap : ℕ) (raw : Qubits reports)
    (π : Equiv.Perm (Positions v)) (p : Report v × Report v) (b : Bool)
    (hWidth : 3*7^v ≤ ((List.ofFn raw).take cap).length) :
    targetTerminalNativeSelector v cap raw + useReportWord v p.1 ∈
      strictUseMeasurementWords MeasurementBasis.z v π b ↔
      (if 3*7^v ≤ ((List.ofFn raw).take cap).length then
        MeasurementBasis.z.decode v π (padComponents _ p)
          (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)
        else none) = some b := by
  rw [if_pos hWidth]
  exact strictUseMeasurementWords_iff MeasurementBasis.z v π (padComponents _ p) _ b

noncomputable def targetTerminalPadReadEquiv (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :
    (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetReadGateStart lam C (compiledTargetWord lam C).length)
        C.outW.length × (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) := by
  let k := targetReadGateStart lam C (compiledTargetWord lam C).length
  have hWidth (s : Fin C.outW.length) : 3*7^v = targetReadPadWidth v lam C (k+s) := by
    let j := Fin.cast (targetTerminalWires_length lam C).symm s
    have hj := targetReadRound_terminal lam C j
    change (targetReadRounds lam C)[k+s.val]? = some (.terminalZ s.val) at hj
    rw [targetReadPadWidth,hj,targetRoundPadWidth]
  let pack := Equiv.piCongrRight (fun _ : Fin C.outW.length => (useReportWord v).prodCongr (useReportWord v))
  exact (targetTerminalPadSplit v lam C hOut).trans
    ((pack.trans (cvqcPrivate1_targetReadPadReindex (fun _ => 3*7^v) hWidth)).prodCongr (Equiv.refl _))

theorem targetTerminalPadReadEquiv_table {v : ℕ} (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup)
    (p : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length
    let m := targetReadPadWidth v lam C
    let before (i : Fin C.outW.length) := p (targetOutputSelection lam C hOut i)
    let width (i : Fin C.outW.length) : 3*7^v = m (k+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    let q (i : Fin C.outW.length) : cvqcPrivate1_RoundWordPad m (k+i.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (width i)))
        ((useReportWord v).prodCongr (useReportWord v) (before i))
    (targetTerminalPadReadEquiv v lam C hOut p).1 = futureUseMasksEquiv m k C.outW.length q := rfl

/-- The translated terminal mask tape uses the final live keys at
the output wire ordinals, with the original width at each clock. -/
theorem targetTerminalPadReadEquiv_passes {v n : ℕ} (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup)
    (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length
    let m := targetReadPadWidth v lam C
    let before (i : Fin C.outW.length) := p (targetOutputSelection lam C hOut i)
    let width (i : Fin C.outW.length) : 3*7^v = m (k+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    let q (i : Fin C.outW.length) : cvqcPrivate1_RoundWordPad m (k+i.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (width i)))
        ((useReportWord v).prodCongr (useReportWord v) (before i))
    R.passes k C.outW.length (targetTerminalPadReadEquiv v lam C hOut p).1 ↔
      ∀ i : Fin C.outW.length, R.select (k+i.val) (R.raw (k+i.val))+(q i).1 ∈ R.accept (k+i.val) := by
  intro k m before width q
  change R.passes k C.outW.length (futureUseMasksEquiv m k C.outW.length q) ↔ _
  exact R.passes_table k C.outW.length q

/-- The original input and prepared gate pads are bijectively the masks
of every literal native read, the final work keys, and the retired keys
at their original instruction cuts. -/
noncomputable def targetOriginalNativeReadPadTapeEquiv {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    ((Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) × targetFreshPadSuffix cut 0 count) ≃
      FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length ×
        ((Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) ×
          TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 count) := by
  intro cut count
  let m := targetReadPadWidth v lam C
  let k := targetReadGateStart lam C count
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  let join : (FutureUseMasks m 0 k × FutureUseMasks m k C.outW.length) ≃ FutureUseMasks m 0 (k+C.outW.length) :=
    (((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length)
      (Nat.zero_add k).symm))).trans (cvqcPrivate1_splitFutureUseMasks m 0 k C.outW.length).symm)
  let length := Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)
  exact (targetOriginalPadTapeEquiv cut 0 count).trans
    (((targetTerminalPadReadEquiv v lam C hOut).prodCongr (targetCompiledSpentPadReadEquiv π split tracks b)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans ((join.trans length).prodCongr (Equiv.refl _)))))

/-- Split the guard of the actual original uniform key tape into its
chronological gate blocks and the original final live packet table.
Both components are read from the very same pad witness. -/
theorem targetOriginalNativeReadPadTapeEquiv_passes {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    let k := targetReadGateStart lam C count
    let final := targetOriginalPadTapeEquiv cut 0 count p
    R.passes 0 (targetReadRounds lam C).length (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 ↔
      targetSpentPadSuffixPasses cut (targetCompiledNativeGateGuard π split tracks b R) 0 count final.2 ∧
      R.passes k C.outW.length (targetTerminalPadReadEquiv v lam C hOut final.1).1 := by
  intro cut count k final
  let m := targetReadPadWidth v lam C
  let gate := (targetCompiledSpentPadReadEquiv π split tracks b final.2).1
  let term := (targetTerminalPadReadEquiv v lam C hOut final.1).1
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length) (Nat.zero_add k).symm)) term
  let joined := (cvqcPrivate1_splitFutureUseMasks m 0 k C.outW.length).symm (gate,atStart)
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  change R.passes 0 (targetReadRounds lam C).length
    ((Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)) joined) ↔ _
  refine (cvqcPrivate1_nativeReadPasses_lengthCast R hLength.symm joined).trans ((cvqcPrivate1_nativeReadPasses_split R 0 k C.outW.length joined).trans ?_)
  rw [(cvqcPrivate1_splitFutureUseMasks m 0 k C.outW.length).apply_symm_apply]
  exact and_congr (cvqcPrivate1_targetCompiledSpentPadReadEquiv_passes π split tracks b R final.2)
    (cvqcPrivate1_nativeReadPasses_startCast R (Nat.zero_add k).symm term)

private theorem cvqcPrivate1_loadedPadTransportAlong_cast {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ) {k j a b : ℕ} (hClock : k = j) (hLength : a = b)
    (p : FutureUseMasks m k a) :
    loadedPadTransportAlong m B W U P terminal j b
      ((Equiv.cast (congrArg (FutureUseMasks m j) hLength))
        ((Equiv.cast (congrArg (fun s => FutureUseMasks m s a) hClock)) p)) ↔
      loadedPadTransportAlong m B W U P terminal k a p := by
  cases hClock
  cases hLength
  rfl

private theorem cvqcPrivate1_loadedPadTransportAlong_split {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ) (k a b : ℕ) (p : FutureUseMasks m k (a+b))
    (hFirst : loadedPadTransportAlong m B W U P P k a (cvqcPrivate1_splitFutureUseMasks m k a b p).1)
    (hLast : loadedPadTransportAlong m B W U P terminal (k+a) b (cvqcPrivate1_splitFutureUseMasks m k a b p).2) :
    loadedPadTransportAlong m B W U P terminal k (a+b) p := by
  induction a generalizing k with
  | zero =>
    change loadedPadTransportAlong m B W U P terminal k b
      ((Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p) at hLast
    exact (cvqcPrivate1_loadedPadTransportAlong_cast W U P terminal rfl (Nat.zero_add b) p).mp hLast
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := cvqcPrivate1_splitFutureUseMasks m (k+1) a b t.2
    change loadedPadTransportAlong m B W U P P k (a+1) (t.1,tail.1) at hFirst
    change loadedPadTransportAlong m B W U P terminal (k+(a+1)) b
      ((Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2) at hLast
    have hTail : loadedPadTransportAlong m B W U P terminal (k+1+a) b tail.2 :=
      (cvqcPrivate1_loadedPadTransportAlong_cast W U P terminal start rfl tail.2).mp hLast
    have hJoined : loadedPadTransportAlong m B W U P terminal k (a+b+1) t :=
      ⟨hFirst.1,ih (k+1) t.2 hFirst.2 hTail⟩
    exact (cvqcPrivate1_loadedPadTransportAlong_cast W U P terminal rfl length p).mp hJoined

theorem loadedPadTransportAlong_table_dep {B : ℕ → Type*} [∀ k, Fintype (B k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (q : ∀ i : Fin h, cvqcPrivate1_RoundWordPad m (k+i.val))
    (hRead : ∀ i : Fin h, ∃ phase : ZMod 2, W (k+i.val) * P (k+i.val) =
      PauliBinary.sign phase • ((wordPadMatrix (q i) ⊗ₖ P (k+i.val+1)) * U (k+i.val))) :
    loadedPadTransportAlong m B W U P P k h (futureUseMasksEquiv m k h q) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) : cvqcPrivate1_RoundWordPad m (k+1+i.val) :=
      Equiv.cast (congrArg (cvqcPrivate1_RoundWordPad m) (e i)) (q i.succ)
    change (∃ phase : ZMod 2, W k * P k =
      PauliBinary.sign phase • ((wordPadMatrix (q ⟨0,Nat.succ_pos h⟩) ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m B W U P P (k+1) h (futureUseMasksEquiv m (k+1) h tail)
    refine ⟨hRead ⟨0,Nat.succ_pos h⟩, ih (k+1) tail (fun i => ?_)⟩
    have hMove {a d : ℕ} (e : a = d) (p : cvqcPrivate1_RoundWordPad m a)
        (hp : ∃ phase : ZMod 2, W a * P a =
          PauliBinary.sign phase • ((wordPadMatrix p ⊗ₖ P (a+1)) * U a)) :
        ∃ phase : ZMod 2, W d * P d =
          PauliBinary.sign phase • ((wordPadMatrix (Equiv.cast (congrArg (cvqcPrivate1_RoundWordPad m) e) p) ⊗ₖ P (d+1)) * U d) := by
      cases e
      exact hp
    exact hMove (e i) (q i.succ) (hRead i.succ)

/-- Replace the terminal bookkeeping by any matrix function with the
same pad on the final carried register. -/
theorem loadedPadTransportAlong_terminal_congr {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P Q Q' : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (tape : FutureUseMasks m k h)
    (hEnd : Q (k+h) = Q' (k+h)) (hc : loadedPadTransportAlong m B W U P Q k h tape) :
    loadedPadTransportAlong m B W U P Q' k h tape := by
  induction h generalizing k with
  | zero => exact hc.trans hEnd
  | succ h ih =>
    exact ⟨hc.1,ih (k+1) tape.2 (by rwa [show k+1+h = k+(h+1) by omega]) hc.2⟩

private theorem cvqcPrivate1_targetGateReadFromTable_transport {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    {clock k count duration : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired)
    (W U : ∀ j, Matrix (NativeMeasuredWord (m j) × B (j+1)) (B j) ℂ) (P : ∀ j, Matrix (B j) (B j) ℂ)
    (p : Spent) :
    let mask (i : Fin count) := Equiv.cast (congrArg
      (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (hWidth i)) ((table p).1 i)
    (∀ i : Fin count, ∃ phase : ZMod 2, W (clock+i.val) * P (clock+i.val) =
      PauliBinary.sign phase • ((wordPadMatrix (mask i) ⊗ₖ P (clock+i.val+1)) * U (clock+i.val))) →
    loadedPadTransportAlong m B W U P P k duration (cvqcPrivate1_targetGateReadFromTable w hWidth hStart hLength table p).1 := by
  intro mask hRead
  exact (cvqcPrivate1_loadedPadTransportAlong_cast W U P P hStart hLength (futureUseMasksEquiv m clock count mask)).mpr
    (loadedPadTransportAlong_table_dep m W U P clock count mask hRead)

/-- The actual compiled Hadamard spent mask is exactly the mask
transported at its single original read. -/
theorem targetCompiledGateSpentReadEquiv_hadamard_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) :
    let m := targetReadPadWidth v lam C
    let k := targetReadGateStart lam C i.val
    let start := targetCompiledPadReadStart lam C
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) p
    let mask : cvqcPrivate1_RoundWordPad m k :=
      Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm)) measured
    (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase • ((wordPadMatrix mask ⊗ₖ P (k+1)) * U k)) →
    loadedPadTransportAlong m B W U P P (start i) (start (i.val+1)-start i)
      (targetCompiledGateSpentReadEquiv π split tracks b i p).1 := by
  intro m k start measured mask hStep
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.h wire) hGate]
  have hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen
  apply cvqcPrivate1_targetGateReadFromTable_transport (fun _ => 1*(3*7^v+3*7^v))
    (cvqcPrivate1_targetCompiledHadamardReadWidth i wire hGate) (cvqcPrivate1_targetCompiledPadReadStart_at i) hLen
    (cvqcPrivate1_targetCompiledHadamardReadTable π split tracks b i wire hGate)
  intro s
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  exact hStep

/-- The actual compiled CCZ spent tape is the sequence of the ten
physical masks together with the two retired key groups. -/
theorem targetCompiledGateSpentReadEquiv_ccz_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i : Fin (compiledTargetWord lam C).length)
    (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) :
    let m := targetReadPadWidth v lam C
    let k := targetReadGateStart lam C i.val
    let start := targetCompiledPadReadStart lam C
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate)) p
    let mask (s : Fin 10) : cvqcPrivate1_RoundWordPad m (k+s.val) :=
      Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (cvqcPrivate1_targetCompiledCCZReadWidth i ![a,d,e] hGate s)) (measured.1.1 s)
    (∀ s : Fin 10, ∃ phase : ZMod 2, W (k+s.val) * P (k+s.val) =
      PauliBinary.sign phase • ((wordPadMatrix (mask s) ⊗ₖ P (k+s.val+1)) * U (k+s.val))) →
    loadedPadTransportAlong m B W U P P (start i) (start (i.val+1)-start i)
      (targetCompiledGateSpentReadEquiv π split tracks b i p).1 := by
  intro m k start measured mask hStep
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  have hLen := cvqcPrivate1_targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen
  exact cvqcPrivate1_targetGateReadFromTable_transport (fun s => (nativeUseLayerGroup s).width v)
    (cvqcPrivate1_targetCompiledCCZReadWidth i ![a,d,e] hGate) (cvqcPrivate1_targetCompiledPadReadStart_at i) hLen
    (cvqcPrivate1_targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate) W U P p hStep

theorem targetCompiledGateSpentReadEquiv_ccz_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (hRetired : targetReadRetiredPads v lam C i = (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v)) :
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate)) p
    cast hRetired (targetCompiledGateSpentReadEquiv π split tracks b i p).2 = (measured.1.2,measured.2) := by
  intro measured
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  change (Equiv.cast hRetired) ((Equiv.cast hRetired.symm) (measured.1.2,measured.2)) = _
  exact (Equiv.cast hRetired).apply_symm_apply _

private theorem cvqcPrivate1_targetSpentPadReadEquiv_transport {B : ℕ → Type*} [∀ k, Fintype (B k)] {K : Type}
    (cut : ℕ → TargetGatePadCut K) (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃ FutureUseMasks m (start k) (start (k+1)-start k) × retired k)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (p : targetSpentPadSuffix cut k h)
    (hGate : targetSpentPadSuffixPasses cut
      (fun j a => loadedPadTransportAlong m B W U P P (start j) (start (j+1)-start j) (localPad j a).1) k h p) :
    loadedPadTransportAlong m B W U P P (start k) (start (k+h)-start k)
      (cvqcPrivate1_targetSpentPadReadEquiv cut m start hStart retired localPad k h p).1 := by
  induction h generalizing k with
  | zero =>
    change loadedPadTransportAlong m B W U P P (start k) (start k-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)) ())
    exact (cvqcPrivate1_loadedPadTransportAlong_cast W U P P rfl (Nat.sub_self (start k)).symm ()).mpr rfl
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let head := (localPad k p.1).1
    let rest := (cvqcPrivate1_targetSpentPadReadEquiv cut m start hStart retired localPad (k+1) h p.2).1
    let aligned := (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail)) rest
    let joined := (cvqcPrivate1_splitFutureUseMasks m (start k) a b).symm (head,aligned)
    have hFirst : loadedPadTransportAlong m B W U P P (start k) a head := hGate.1
    have hLast₀ : loadedPadTransportAlong m B W U P P (start (k+1)) b rest := ih (k+1) p.2 hGate.2
    have hLast : loadedPadTransportAlong m B W U P P (start k+a) b aligned :=
      (cvqcPrivate1_loadedPadTransportAlong_cast W U P P hTail rfl rest).mpr hLast₀
    have hSplit := cvqcPrivate1_loadedPadTransportAlong_split W U P P (start k) a b joined
    rw [(cvqcPrivate1_splitFutureUseMasks m (start k) a b).apply_symm_apply] at hSplit
    change loadedPadTransportAlong m B W U P P (start k) (start (k+(h+1))-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)) joined)
    exact (cvqcPrivate1_loadedPadTransportAlong_cast W U P P rfl hLen joined).mpr (hSplit hFirst hLast)

/-- The exact original gate-tape bijection concatenates its individual
physical pad transports on the same carried register. -/
theorem targetCompiledSpentPadReadEquiv_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let start := targetCompiledPadReadStart lam C
    let m := targetReadPadWidth v lam C
    let count := (compiledTargetWord lam C).length
    targetSpentPadSuffixPasses cut (fun j a => loadedPadTransportAlong m B W U P P
      (start j) (start (j+1)-start j) (targetCompiledGateSpentReadEquiv π split tracks b j a).1) 0 count spent →
    loadedPadTransportAlong m B W U P P 0 (targetReadGateStart lam C count)
      (targetCompiledSpentPadReadEquiv π split tracks b spent).1 := by
  intro cut start m count hGate
  have hZero : start 0 = 0 := rfl
  have hEnd : start (0+count)-start 0 = targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero,Nat.zero_add]
    simp only [start,targetCompiledPadReadStart,count,Nat.min_self]
  let table := cvqcPrivate1_targetSpentPadReadEquiv cut m start (cvqcPrivate1_targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) 0 count spent
  apply (cvqcPrivate1_loadedPadTransportAlong_cast W U P P hZero hEnd table.1).mpr
  exact cvqcPrivate1_targetSpentPadReadEquiv_transport cut m start (cvqcPrivate1_targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) W U P 0 count spent hGate

/-- Join the original gate transports with the final live-register
measurement window using the actual complete uniform tape equivalence. -/
theorem targetOriginalNativeReadPadTapeEquiv_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ)
    (p : (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    let k := targetReadGateStart lam C count
    let final := targetOriginalPadTapeEquiv cut 0 count p
    let m := targetReadPadWidth v lam C
    loadedPadTransportAlong m B W U P P 0 k (targetCompiledSpentPadReadEquiv π split tracks b final.2).1 →
    loadedPadTransportAlong m B W U P terminal k C.outW.length (targetTerminalPadReadEquiv v lam C hOut final.1).1 →
    loadedPadTransportAlong m B W U P terminal 0 (targetReadRounds lam C).length
      (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 := by
  intro cut count k final m hGate hTerminal
  let gate := (targetCompiledSpentPadReadEquiv π split tracks b final.2).1
  let term := (targetTerminalPadReadEquiv v lam C hOut final.1).1
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length) (Nat.zero_add k).symm)) term
  let joined := (cvqcPrivate1_splitFutureUseMasks m 0 k C.outW.length).symm (gate,atStart)
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  change loadedPadTransportAlong m B W U P terminal 0 (targetReadRounds lam C).length
    ((Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)) joined)
  apply (cvqcPrivate1_loadedPadTransportAlong_cast W U P terminal rfl hLength.symm joined).mpr
  have hSplit := cvqcPrivate1_loadedPadTransportAlong_split W U P terminal 0 k C.outW.length joined
  rw [(cvqcPrivate1_splitFutureUseMasks m 0 k C.outW.length).apply_symm_apply] at hSplit
  exact hSplit hGate ((cvqcPrivate1_loadedPadTransportAlong_cast W U P terminal (Nat.zero_add k).symm rfl term).mpr hTerminal)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHadamardClearStep


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate2_HadamardWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The under-pad H preparation uses the original logical frame
correction, so its accepted surviving clear row is ready for the next
compiled instruction. -/
noncomputable def targetHadamardDecodedPlainInput {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ) :
    cvqcPrivate2_HadamardWord v × (RegisterBasis v n × R) → ℂ :=
  let frame := Function.update (fun _ : Fin n => (false,false)) i b
  let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
  ((1 : Matrix (cvqcPrivate2_HadamardWord v) (cvqcPrivate2_HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ targetHadamardPauliPlainInput v n π i ψ

private theorem cvqcPrivate2_targetHadamardFault_flip {v : ℕ} (q : cvqcPrivate2_HadamardWord v × cvqcPrivate2_HadamardWord v) :
    let g := NativeUseGroup.hadamard 0
    let e := nativeUseFaultPacket v g q false
    let f := nativeUseFaultPacket v g q true
    q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f) := by
  intro g e f
  have h := congrArg Prod.fst ((nativeUseGroupFaultEquiv v g).apply_symm_apply q)
  exact h.symm

/-- A low original H Fourier label leaves either zero or the correctly
de-framed ideal H row, coherently retaining the entire reference. -/
theorem targetHadamardDecodedPlainInput_lowWeight {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ)
    (q : cvqcPrivate2_HadamardWord v × cvqcPrivate2_HadamardWord v) (y : cvqcPrivate2_HadamardWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b)) (hLow : nativeUseGroupLowWeight v (.hadamard 0) q) :
    let g := NativeUseGroup.hadamard 0
    let e := nativeUseFaultPacket v g q false
    let f := nativeUseFaultPacket v g q true
    let z : Pad (Positions v) := ⟨0,0⟩
    let raw := (packBellWords v 1).symm (y+q.1) 0
    let clear : RegisterBasis v n × R → ℂ := fun c =>
      encodeRegister v n (Equiv.refl _) (fun _ => z) (logicalHadamardAt i ψ) c.1 c.2
    (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q.1,c)) =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) z z z (raw.1 ∘ π,raw.2 ∘ π) b • clear else 0 := by
  intro g e f z raw clear
  let k := Function.update (fun _ : Fin n => z) i (absorbLogicalFrame (Equiv.refl _) z b.1 b.2)
  let frame := Function.update (fun _ : Fin n => (false,false)) i b
  let label (j : Fin n) : Pad (Positions v) := ⟨dataMask (frame j).1,dataMask (frame j).2⟩
  let F := packetBankPadMatrix (Equiv.refl _) label ⊗ₖ (1 : Matrix R R ℂ)
  let padded (c : RegisterBasis v n × R) :=
    encodeRegister v n (Equiv.refl _) k (logicalHadamardAt i ψ) c.1 c.2
  let valid := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  let coef := authenticatedHadamardCoeff v (Equiv.refl _) z z z (raw.1 ∘ π,raw.2 ∘ π) b
  have hReads : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) =
      if valid then coef • padded else 0 := by
    funext c
    have h := loadedHadamard_nativeSlice_lowWeight v n π i ψ y b e f hY (hLow false) (hLow true) c.1 c.2
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = _
    rw [cvqcPrivate2_targetHadamardFault_flip q]
    by_cases hc : valid
    · simpa only [valid,if_pos hc,Pi.smul_apply,smul_eq_mul,coef,padded,raw,k,z,cvqcPrivate2_targetHadamardFault_flip q] using h
    · simpa only [valid,if_neg hc,Pi.zero_apply] using h
  have hKey : label = k := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [label,k,frame,Function.update_self]
      simp [absorbLogicalFrame,logicalPhysicalMask,z]
    · simp only [label,k,frame,Function.update_of_ne hj]
      have hz : dataMask (ι := Fin (7^v)) false = 0 := by
        funext a
        simp [dataMask]
      rw [hz]
  have hClear : Fᴴ *ᵥ padded = clear := by
    unfold F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hKey]
    exact packetBankPadMatrix_adj_tensor_decodeFrame v n (Equiv.refl _) k (logicalHadamardAt i ψ)
  change (fun c => (((1 : Matrix (cvqcPrivate2_HadamardWord v) (cvqcPrivate2_HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ
    targetHadamardPauliPlainInput v n π i ψ) (y+q.1,c)) = if valid then coef • clear else 0
  rw [nativePacket_row_tensor,hReads]
  by_cases h : valid
  · rw [if_pos h,if_pos h,Matrix.mulVec_smul,hClear]
  · rw [if_neg h,if_neg h,Matrix.mulVec_zero]

/-- A checked trap hit kills the under-pad H row as well as its
arbitrary carried ciphertext continuation. -/
theorem targetHadamardDecodedPlainInput_trapZero {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ)
    (q : cvqcPrivate2_HadamardWord v × cvqcPrivate2_HadamardWord v) (y : cvqcPrivate2_HadamardWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b)) (hTrap : ¬ nativeUseGroupAvoidsTrap v π (.hadamard 0) q) :
    (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q.1,c)) = 0 := by
  let e := nativeUseFaultPacket v (.hadamard 0) q false
  let f := nativeUseFaultPacket v (.hadamard 0) q true
  have hHit : ¬ ((MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∧
      (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :=
    fun h => hTrap ((nativeUseHadamard_avoidsTrap v π 0 q).mpr h)
  have hRow : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = 0 := by
    funext c
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
    rw [cvqcPrivate2_targetHadamardFault_flip q]
    exact hadamardLoaded_trap_zero v n π i ψ y b e f hY hHit c
  unfold targetHadamardDecodedPlainInput
  rw [nativePacket_row_tensor,hRow,Matrix.mulVec_zero]

theorem targetHadamardDecodedRow_mass_eq {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (i : Fin n) (b : BellLabel)
    (u : cvqcPrivate2_HadamardWord v × (RegisterBasis v n × R) → ℂ) (w : cvqcPrivate2_HadamardWord v) :
    let frame := Function.update (fun _ : Fin n => (false,false)) i b
    let F := packetBankPadMatrix (Equiv.refl (Positions v))
      (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
    nativePlainMass (fun c =>
      (((1 : Matrix (cvqcPrivate2_HadamardWord v) (cvqcPrivate2_HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ u) (w,c)) =
      nativePlainMass (fun c => u (w,c)) := by
  intro frame F
  have hF : (Fᴴ)ᴴ * Fᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    unfold F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      packetBankPadMatrix_mul_conjTranspose,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [nativePacket_row_tensor]
  exact nativePlainMass_isometry Fᴴ hF _

/-- Summing every strict original H Bell refinement consumes at most
the incoming clear mass, even for an arbitrary physical input row.
The decoded frame preserves each individual row mass. -/
theorem targetHadamardDecodedRow_refinementMass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (u : cvqcPrivate2_HadamardWord v × (RegisterBasis v n × R) → ℂ) (q : cvqcPrivate2_HadamardWord v) :
    let read (b : BellLabel) :=
      let frame := Function.update (fun _ : Fin n => (false,false)) i b
      let F := packetBankPadMatrix (Equiv.refl (Positions v))
        (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
      ((1 : Matrix (cvqcPrivate2_HadamardWord v) (cvqcPrivate2_HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ u
    (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (fun c => read b (y+q,c))) ≤ nativePlainMass u := by
  intro read
  let effect (y : cvqcPrivate2_HadamardWord v) := nativePlainMass (fun c => u (y+q,c))
  let decoder (y : cvqcPrivate2_HadamardWord v) : Option BellLabel := nativeUseDecodeWord v π (.hadamard 0) y
  have hMeasure (b : BellLabel) (y : cvqcPrivate2_HadamardWord v) :
      y ∈ strictBellWords v 1 π (fun _ => b) ↔ decoder y = some b := by
    let d : UseDecodedRecord := (fun _ => b,default)
    exact nativeUseGroupAcceptSet_mem_iff_decode v π d (.hadamard 0) y
  have hRow (b : BellLabel) (y : cvqcPrivate2_HadamardWord v) :
      nativePlainMass (fun c => read b (y+q,c)) = effect y :=
    targetHadamardDecodedRow_mass_eq v n i b u (y+q)
  simp only [hRow]
  change (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) ≤ _
  have hSum (b : BellLabel) : (∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) =
      ∑ y : cvqcPrivate2_HadamardWord v, if decoder y = some b then effect y else 0 := by
    have hs : strictBellWords v 1 π (fun _ => b) =
        Finset.univ.filter (fun y => decoder y = some b) := by
      ext y
      simpa using hMeasure b y
    rw [hs,Finset.sum_filter]
  rw [show (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) =
      ∑ y : cvqcPrivate2_HadamardWord v, ∑ b : BellLabel, if decoder y = some b then effect y else 0 by
    simp only [hSum]; exact Finset.sum_comm]
  have hEach (y : cvqcPrivate2_HadamardWord v) :
      (∑ b : BellLabel, if decoder y = some b then effect y else 0) ≤ effect y := by
    cases h : decoder y with
    | none => simp only [reduceCtorEq,if_false,Finset.sum_const_zero]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    | some b => simp
  refine (Finset.sum_le_sum fun y _ => hEach y).trans ?_
  unfold effect nativePlainMass
  rw [show (∑ y : cvqcPrivate2_HadamardWord v, ∑ c, ‖u (y+q,c)‖^2) = ∑ y : cvqcPrivate2_HadamardWord v, ∑ c, ‖u (y,c)‖^2 from
    Equiv.sum_comp (Equiv.addRight q) (fun y => ∑ c, ‖u (y,c)‖^2)]
  exact le_of_eq (Fintype.sum_prod_type (fun x => ‖u x‖^2)).symm

/-- The strict Hadamard family consumes at most the incoming clear
mass on the original encoded input and fresh Bell resource. -/
theorem targetHadamardDecodedPlainInput_refinementMass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ) (q : cvqcPrivate2_HadamardWord v) :
    (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q,c))) ≤
      nativePlainMass (targetHadamardPauliPlainInput v n π i ψ) :=
  targetHadamardDecodedRow_refinementMass_le v n π i (targetHadamardPauliPlainInput v n π i ψ) q

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open NativeFixedTranscript
open scoped Classical

/-- Extract only the verifier's packet from the complete original
reply. All bytes stay in the physical response operator. -/
noncomputable def targetRoundNativeSelector (v cap : ℕ) {reports : ℕ} :
    (r : Option TargetReadRound) → Qubits reports → NativeMeasuredWord (targetRoundPadWidth v r)
  | some (.hadamard _) => targetHadamardNativeSelector v cap
  | some (.ccz _ s) => targetCCZGroupNativeSelector v (nativeUseLayerGroup s) cap
  | some (.terminalZ _) => targetTerminalNativeSelector v cap
  | none => fun _ => 0

/-- The verifier equations for one fixed refinement of the literal
logical and terminal records. -/
noncomputable def targetRoundNativeAccept {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length) :
    (r : Option TargetReadRound) → Finset (NativeMeasuredWord (targetRoundPadWidth v r))
  | some (.hadamard i) => if h : i < (compiledTargetWord lam C).length then
      strictBellWords v 1 π (fun _ => b.hadamard ⟨i,h⟩) else ∅
  | some (.ccz i s) => if h : i < (compiledTargetWord lam C).length then
      nativeUseGroupAcceptSet v π (b.ccz ⟨i,h⟩) (nativeUseLayerGroup s) else ∅
  | some (.terminalZ i) => if h : i < C.outW.length then
      strictUseMeasurementWords MeasurementBasis.z v π (output ⟨i,h⟩) else ∅
  | none => ∅

/-- The native physical suffix uses the actual step, announcement and
complete reply at each round. The hidden refinements only determine its
private strict acceptance fibres. -/
noncomputable def targetNativePauliPath {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    NativePacketReadPath ambient (targetReadPadWidth v lam C) where
  step := step
  msg := msg
  raw := raw
  select k := targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)
  accept k := targetRoundNativeAccept π b output ((targetReadRounds lam C)[k]?)

/-- The fixed Pauli refinement of an original adaptive target path, with
the actual prover step, full response, and actual verifier announcements. -/
noncomputable def targetNativePauliPath_adaptive {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript) :
    NativePacketReadPath P.n (targetReadPadWidth v lam C) :=
  let S := NativePacketPathFields.adaptive P next start (targetReadRounds lam C).length a tr
  targetNativePauliPath π cap b output S.step S.msg S.raw

theorem targetNativePauliPath_adaptive_records {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length) :
    (targetNativePauliPath_adaptive π cap b output P next start a tr).records 0 (targetReadRounds lam C).length =
      adaptiveRecords P next start (targetReadRounds lam C).length a tr := by
  exact NativePacketPathFields.adaptive_readPath_records P next start (targetReadRounds lam C).length a tr hLen
    (fun k => targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?))
    (fun k => targetRoundNativeAccept π b output ((targetReadRounds lam C)[k]?))

/-- At a literal Hadamard descriptor, the selector and acceptance fibre
are the actual clipped Bell record and its original strict decoder. -/
theorem targetNativePauliPath_hadamard {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v)
    (left right : Report v × Report v) :
    let k := targetReadGateStart lam C i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let r := raw k
    2*(3*7^v) ≤ ((List.ofFn r).take cap).length →
    let pad := (targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,left,right)).2
    let hW : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let moved := (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) hW)) pad
    path.select k r + moved.1 ∈ path.accept k ↔
      (if 2*(3*7^v) ≤ ((List.ofFn r).take cap).length then
        decodeBell v π (padComponents _ (old wire)) (padComponents _ left)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn r).take cap).getD j.val false) 0)
        else none) = some (b.hadamard i) := by
  intro k path r hWidth pad hW moved
  let descriptor := (targetReadRounds lam C)[k]?
  have hDesc : descriptor = some (.hadamard i.val) := targetReadRound_hadamard lam C i wire hGate
  have hLift (d : Option TargetReadRound) (e : some (TargetReadRound.hadamard i.val) = d) :
      targetRoundNativeSelector v cap d r +
        ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
          (congrArg (targetRoundPadWidth v) e))) pad).1 ∈
        targetRoundNativeAccept π b output d ↔
      targetHadamardNativeSelector v cap r + pad.1 ∈ strictBellWords v 1 π (fun _ => b.hadamard i) := by
    cases e
    dsimp only [targetRoundNativeSelector,targetRoundNativeAccept]
    rw [dif_pos i.isLt]
    rfl
  exact (hLift descriptor hDesc.symm).trans
    (targetHadamardOriginalPadEquiv_accept v cap π wire (b.hadamard i) old left right r hWidth)

private theorem cvqcPrivate3_targetRoundNativeTest_cast {v lam reports : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    {d d' : Option TargetReadRound} (e : d = d') (raw : Qubits reports)
    (p : NativeMeasuredWord (targetRoundPadWidth v d) × NativeMeasuredWord (targetRoundPadWidth v d)) :
    (targetRoundNativeSelector v cap d' raw +
        ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
          (congrArg (targetRoundPadWidth v) e))) p).1 ∈ targetRoundNativeAccept π b output d') ↔
      targetRoundNativeSelector v cap d raw + p.1 ∈ targetRoundNativeAccept π b output d := by
  cases e
  rfl

/-- The ten scheduled CCZ tests on the complete native transcript
are exactly the strict original selected-bank decoder. -/
theorem targetNativePauliPath_ccz {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (compiledTargetWord lam C).length) (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (op j))) :
    let k := targetReadGateStart lam C i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let select := targetCCZOperandEmbedding lam C i op hGate
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)) key
    let width (s : Fin 10) := (step (k+s.val)).outW.length
    let reads (s : Fin 10) : Qubits (width s) := raw (k+s.val)
    let pads := (targetCCZCompletePadCut select split tracks π (b.order i) (b.ccz i)).reindex
      (old,targetCCZPhysicalFreshPads key)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
      (targetCCZNativeRawTape v cap width reads) = some (b.ccz i) ↔
    ∀ s : Fin 10,
      let e := (targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate).symm
      let moved : NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) ×
          NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) :=
        (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (congrArg (targetRoundPadWidth v) e))) (pads.2.1.1 s)
      path.select (k+s.val) (reads s) + moved.1 ∈ path.accept (k+s.val) := by
  intro k path select p width reads pads
  refine (targetCCZCompletePadCut_accept select split tracks π (b.order i) (b.ccz i) key old hKey cap width reads).trans ?_
  apply forall_congr'
  intro s
  let e := (targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate).symm
  dsimp only
  simpa only [path,targetNativePauliPath,targetRoundNativeSelector,targetRoundNativeAccept,dif_pos i.isLt] using
    (cvqcPrivate3_targetRoundNativeTest_cast π cap b output e (reads s) (pads.2.1.1 s)).symm

/-- The final Z reply on the actual output wire uses the same original
key and report as the verifier's strict terminal callback. -/
theorem targetNativePauliPath_terminal {v lam ambient : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (targetTerminalWires lam C).length) (p : Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length+i.val
    let path := targetNativePauliPath π cap b output step msg raw
    let r := raw k
    3*7^v ≤ ((List.ofFn r).take cap).length →
    let e := (targetReadRound_terminal lam C i).symm
    let moved : NativeMeasuredWord (targetReadPadWidth v lam C k) × NativeMeasuredWord (targetReadPadWidth v lam C k) :=
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (congrArg (targetRoundPadWidth v) e))) ((useReportWord v).prodCongr (useReportWord v) p)
    path.select k r + moved.1 ∈ path.accept k ↔
      (if 3*7^v ≤ ((List.ofFn r).take cap).length then
        MeasurementBasis.z.decode v π (padComponents _ p)
          (nativeRawPacket (reports := 1) (fun j => ((List.ofFn r).take cap).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  intro k path r hWidth e moved
  have hI : i.val < C.outW.length := by simpa only [targetTerminalWires_length] using i.isLt
  refine (cvqcPrivate3_targetRoundNativeTest_cast π cap b output e r ((useReportWord v).prodCongr (useReportWord v) p)).trans ?_
  simp only [targetRoundNativeSelector,targetRoundNativeAccept,dif_pos hI,Equiv.prodCongr_apply,Prod.map]
  exact targetTerminalNativeSelector_accept v cap r π p (output (Fin.cast (targetTerminalWires_length lam C) i)) hWidth

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHadamardLoadedInputChart


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Join the two original H resource endpoints and the entire incoming
live data bank, using their literal physical preparation addresses. -/
def targetHadamardLoadedPlace {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    Fin (2+cvqcPrivate4_Width lam C) × Fin (3*7^v) ↪ Fin ambient := by
  let E : Fin 2 ⊕ Fin (cvqcPrivate4_Width lam C) ≃ Fin (2+cvqcPrivate4_Width lam C) := finSumFinEquiv
  let resource := targetHadamardResourceAddress v depth lam C i q hGate
  let cell (p : (Fin 2 ⊕ Fin (cvqcPrivate4_Width lam C)) × Fin (3*7^v)) : PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
    match p.1 with
    | .inl r => resource (r,p.2)
    | .inr a => chart.place (a,p.2)
  have hDisjoint (r : Fin 2) (a : Fin (cvqcPrivate4_Width lam C)) (j k : Fin (3*7^v)) : resource (r,j) ≠ chart.place (a,k) := by
    intro he
    have h := congrArg (fun a => a.1.val) he
    have hf := chart.earlier a k
    change (targetHadamardResourceAddress v depth lam C i q hGate (r,j)).1.val = (chart.place (a,k)).1.val at h
    rw [targetHadamardResourceAddress_job] at h
    omega
  have hCell : Function.Injective cell := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    cases r with
    | inl r =>
      cases s with
      | inl s =>
        have e : (r,j) = (s,k) := resource.injective h
        have hPos : j = k := congrArg Prod.snd e
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst e)) hPos
      | inr s => exact (hDisjoint r s j k h).elim
    | inr r =>
      cases s with
      | inl s => exact (hDisjoint s r k j h.symm).elim
      | inr s =>
        have e : (r,j) = (s,k) := chart.place.injective h
        have hPos : j = k := congrArg Prod.snd e
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst e)) hPos
  exact ((E.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨cell,hCell⟩).trans global

theorem targetHadamardLoadedPlace_fresh {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (r : Fin 2) (j : Fin (3*7^v)) :
    targetHadamardLoadedPlace i q hGate chart global (finSumFinEquiv (.inl r),j) =
      global (targetHadamardResourceAddress v depth lam C i q hGate (r,j)) := by
  unfold targetHadamardLoadedPlace
  simp only [Function.Embedding.trans_apply,Function.Embedding.coe_prodMap,Prod.map,
    Equiv.toEmbedding_apply,Function.Embedding.refl_apply,Equiv.symm_apply_apply]
  rfl

theorem targetHadamardLoadedPlace_live {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (r : Fin (cvqcPrivate4_Width lam C)) (j : Fin (3*7^v)) :
    targetHadamardLoadedPlace i q hGate chart global (finSumFinEquiv (.inr r),j) = global (chart.place (r,j)) := by
  unfold targetHadamardLoadedPlace
  simp only [Function.Embedding.trans_apply,Function.Embedding.coe_prodMap,Prod.map,
    Equiv.toEmbedding_apply,Function.Embedding.refl_apply,Equiv.symm_apply_apply]
  rfl

private def cvqcPrivate4_targetHadamardTwoPackets (v : ℕ) : (Fin 2 → Report v) ≃ BellRecord v where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv p := rfl

/-- The original H input basis exposes its two prepared endpoints, the
full live register, and every coordinate outside their joint footprint. -/
noncomputable def targetHadamardLoadedInputEquiv {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    Qubits ambient ≃ LoadedHadamardBasis v (cvqcPrivate4_Width lam C) (AmbientPacketReference (targetHadamardLoadedPlace i q hGate chart global)) :=
  let E : Fin 2 ⊕ Fin (cvqcPrivate4_Width lam C) ≃ Fin (2+cvqcPrivate4_Width lam C) := finSumFinEquiv
  let placed := ambientPacketBasis (targetHadamardLoadedPlace i q hGate chart global)
  let split := (Equiv.arrowCongr E.symm (Equiv.refl (Report v))).trans (Equiv.sumArrowEquivProdArrow _ _ (Report v))
  placed.trans (((split.trans ((cvqcPrivate4_targetHadamardTwoPackets v).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The H gadget pair and incoming live coordinates in the loaded basis
are literally the original roster packet words and preserve the original
H gate's left, right and surviving slot order. -/
theorem targetHadamardLoadedInputEquiv_at {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) (x : Qubits ambient) :
    let E := targetHadamardLoadedInputEquiv i q hGate chart global
    let fresh := (ambientPacketBasis ((targetHadamardResourceAddress v depth lam C i q hGate).trans global) x).1
    (E x).1 = (fresh 0,fresh 1) ∧ (E x).2.1 = (ambientPacketBasis (chart.place.trans global) x).1 := by
  intro E fresh
  let F : Fin 2 ⊕ Fin (cvqcPrivate4_Width lam C) ≃ Fin (2+cvqcPrivate4_Width lam C) := finSumFinEquiv
  let place := targetHadamardLoadedPlace i q hGate chart global
  have hFresh (r : Fin 2) (p : Positions v) :
      (ambientPacketBasis place x).1 (F (.inl r)) p = fresh r p := by
    rw [ambientPacketBasis_used]
    have hAt := targetHadamardLoadedPlace_fresh i q hGate chart global r (finProdFinEquiv p)
    change place (F (.inl r),finProdFinEquiv p) = _ at hAt
    rw [hAt]
    rfl
  have hLive (a : Fin (cvqcPrivate4_Width lam C)) (p : Positions v) :
      (ambientPacketBasis place x).1 (F (.inr a)) p = (ambientPacketBasis (chart.place.trans global) x).1 a p := by
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hAt := targetHadamardLoadedPlace_live i q hGate chart global a (finProdFinEquiv p)
    change place (F (.inr a),finProdFinEquiv p) = _ at hAt
    rw [hAt]
    rfl
  exact ⟨Prod.ext (funext (hFresh 0)) (funext (hFresh 1)),funext fun a => funext (hLive a)⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGateBasis


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate5_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

def targetGateFreshBasisAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.h _) => BellRecord v
  | some (.ccz _ _ _) => TargetCCZGateFreshBasis v
  | none => Unit

def targetGateFreshBasis (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Type :=
  targetGateFreshBasisAt v (compiledTargetWord lam C)[i]?

def targetGateRetiredBasisAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => TargetCCZGateRetiredBasis v
  | _ => Unit

def targetGateRetiredBasis (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Type :=
  targetGateRetiredBasisAt v (compiledTargetWord lam C)[i]?

noncomputable instance targetGateFreshBasisFintype (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Fintype (targetGateFreshBasis v lam C i) := by
  unfold targetGateFreshBasis targetGateFreshBasisAt
  split <;> infer_instance

noncomputable instance targetGateRetiredBasisFintype (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Fintype (targetGateRetiredBasis v lam C i) := by
  unfold targetGateRetiredBasis targetGateRetiredBasisAt
  split <;> infer_instance

/-- The original fresh packets are arranged in compiled instruction order. -/
def targetGateFutureBasis (v lam : ℕ) (C : TargetCircuit) : ℕ → ℕ → Type
  | _,0 => Unit
  | i,h+1 => targetGateFreshBasis v lam C i × targetGateFutureBasis v lam C (i+1) h

/-- Retired packets are carried without changing their original values. -/
def targetGatePastBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) : ℕ → Type
  | 0 => R
  | i+1 => targetGateRetiredBasis v lam C i × targetGatePastBasis v lam C R i

noncomputable instance targetGateFutureBasisFintype (v lam : ℕ) (C : TargetCircuit) : ∀ i h, Fintype (targetGateFutureBasis v lam C i h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | i,h+1 => @instFintypeProd _ _ inferInstance (targetGateFutureBasisFintype v lam C (i+1) h)

noncomputable instance targetGatePastBasisFintype (v lam : ℕ) (C : TargetCircuit) (R : Type) [Fintype R] : ∀ i, Fintype (targetGatePastBasis v lam C R i)
  | 0 => inferInstanceAs (Fintype R)
  | i+1 => @instFintypeProd _ _ inferInstance (targetGatePastBasisFintype v lam C R i)

/-- Each whole-gate boundary retains the full compiled register, the
original unopened state and all earlier retired packets. -/
abbrev TargetGateBoundaryBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  RegisterBasis v (cvqcPrivate5_Width lam C) ×
    (targetGateFutureBasis v lam C i ((compiledTargetWord lam C).length-i) × targetGatePastBasis v lam C R i)

abbrev TargetGateOutside (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  targetGateFutureBasis v lam C (i+1) ((compiledTargetWord lam C).length-(i+1)) × targetGatePastBasis v lam C R i

theorem targetGateRemaining_succ {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    (compiledTargetWord lam C).length-i.val = (compiledTargetWord lam C).length-(i.val+1)+1 := by
  have hi := i.isLt
  omega

noncomputable def targetGateBoundaryOpen {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) :
    TargetGateBoundaryBasis v lam C R i ≃
      RegisterBasis v (cvqcPrivate5_Width lam C) × targetGateFreshBasis v lam C i × TargetGateOutside v lam C R i :=
  let length := Equiv.cast (congrArg (targetGateFutureBasis v lam C i.val) (targetGateRemaining_succ i))
  (Equiv.refl _).prodCongr ((length.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def targetGateBoundaryClose {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) :
    (RegisterBasis v (cvqcPrivate5_Width lam C) × targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i) ≃
      TargetGateBoundaryBasis v lam C R (i.val+1) where
  toFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem targetGateFresh_hadamard {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate5_Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) : targetGateFreshBasis v lam C i = BellRecord v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateFreshBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

theorem targetGateRetired_hadamard {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate5_Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) : targetGateRetiredBasis v lam C i = Unit := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateRetiredBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

theorem targetGateFresh_ccz {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate5_Width lam C))
    (h : (compiledTargetWord lam C)[i] = .ccz x y z) : targetGateFreshBasis v lam C i = TargetCCZGateFreshBasis v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateFreshBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

theorem targetGateRetired_ccz {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate5_Width lam C))
    (h : (compiledTargetWord lam C)[i] = .ccz x y z) : targetGateRetiredBasis v lam C i = TargetCCZGateRetiredBasis v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateRetiredBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

/-- The literal H local matrix opens its two original fresh packet
coordinates and leaves future and retired coordinates as its reference. -/
noncomputable def targetGateHadamardInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate5_Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    TargetGateBoundaryBasis v lam C R i ≃ LoadedHadamardBasis v (cvqcPrivate5_Width lam C) (TargetGateOutside v lam C R i) :=
  (targetGateBoundaryOpen R i).trans (((Equiv.prodAssoc _ _ _).symm).trans
    ((((Equiv.prodComm _ _).trans ((Equiv.cast (targetGateFresh_hadamard v i r h)).prodCongr (Equiv.refl _))).prodCongr
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

noncomputable def targetGateHadamardOutput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate5_Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    (RegisterBasis v (cvqcPrivate5_Width lam C) × TargetGateOutside v lam C R i) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
  let insert : TargetGateOutside v lam C R i ≃ targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i :=
    (Equiv.uniqueProd _ Unit).symm.trans ((Equiv.cast (targetGateRetired_hadamard v i r h).symm).prodCongr (Equiv.refl _))
  ((Equiv.refl _).prodCongr insert).trans (targetGateBoundaryClose R i)

abbrev TargetCCZGateOutside (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ)
    (operand : Fin 3 ↪ Fin (cvqcPrivate5_Width lam C)) :=
  (Fin 3 → GadgetMemberEndpoint 2 → Report v) × ((OutsideSelection operand → Report v) × TargetGateOutside v lam C R i)

noncomputable instance targetCCZGateOutsideFintype {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (cvqcPrivate5_Width lam C)) :
    Fintype (TargetCCZGateOutside v lam C R i operand) := by
  let selectedComplement : Fintype (OutsideSelection operand) :=
    Fintype.ofInjective (fun j : OutsideSelection operand => j.val) Subtype.val_injective
  let unknown : Fintype (OutsideSelection operand → Report v) :=
    @Pi.instFintype _ _ (Classical.decEq _) selectedComplement (fun _ => inferInstance)
  let inactive : Fintype (Fin 3 → GadgetMemberEndpoint 2 → Report v) := Pi.instFintype
  let future := targetGateFutureBasisFintype v lam C (i.val+1) ((compiledTargetWord lam C).length-(i.val+1))
  let past := targetGatePastBasisFintype v lam C R i.val
  exact @instFintypeProd _ _ inactive (@instFintypeProd _ _ unknown (@instFintypeProd _ _ future past))

noncomputable def targetGateCCZInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate5_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (cvqcPrivate5_Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    TargetGateBoundaryBasis v lam C R i ≃ NativeUseRegister v split tracks 0 (TargetCCZGateOutside v lam C R i operand) :=
  (targetGateBoundaryOpen R i).trans (((Equiv.refl _).prodCongr ((Equiv.cast (targetGateFresh_ccz v i x y z h)).prodCongr
    (Equiv.refl _))).trans (targetCCZSelectedRegisterInput v operand split tracks selected _))

noncomputable def targetGateCCZOutput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate5_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (cvqcPrivate5_Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
  (targetCCZSelectedRegisterOutput v operand split tracks _).trans
    (((Equiv.refl _).prodCongr ((Equiv.cast (targetGateRetired_ccz v i x y z h).symm).prodCongr (Equiv.refl _))).trans
      (targetGateBoundaryClose R i))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate6_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private abbrev cvqcPrivate6_PadPair (v : ℕ) := Report v × Report v

/-- The original retained ciphertext pads of one CCZ gate, on the lower
outputs and every unopened member endpoint. -/
noncomputable def targetCCZGateRetiredPad {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseDiscardedPads (cvqcPrivate6_PadPair v) × TargetCCZInactivePads v) :
    Matrix (TargetCCZGateRetiredBasis v) (TargetCCZGateRetiredBasis v) ℂ :=
  let lower := packetBankPadMatrix π (fun j : Fin 6 =>
    let s := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
    padComponents _ (p.1 s.1 s.2))
  let inactive := (packetBankPadMatrix π (fun s : Fin 3 × GadgetMemberEndpoint 2 =>
    padComponents _ (p.2 s.1 s.2))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  lower ⊗ₖ inactive

/-- The actual fresh pads on a whole original CCZ bank, in physical
packet coordinates prior to opening the selected member. -/
noncomputable def targetCCZGateFreshPad {v : ℕ} (π : Equiv.Perm (Positions v)) (p : TargetCCZPhysicalFreshPads v) :
    Matrix (TargetCCZGateFreshBasis v) (TargetCCZGateFreshBasis v) ℂ :=
  packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ packetBankPadMatrix π (padComponents _ ∘ p.2)

/-- The original compiled fresh pad fields indexed by the actual gate. -/
private def cvqcPrivate6_targetGateFreshKeysAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.h _) => cvqcPrivate6_PadPair v × cvqcPrivate6_PadPair v
  | some (.ccz _ _ _) => TargetCCZPhysicalFreshPads v
  | none => Unit

private theorem cvqcPrivate6_targetGateFreshKeysAt_actual {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) :
    (targetCompiledGatePadCut π split tracks b i).Fresh = cvqcPrivate6_targetGateFreshKeysAt v (compiledTargetWord lam C)[i]? := by
  by_cases hi : i < (compiledTargetWord lam C).length
  · let j : Fin (compiledTargetWord lam C).length := ⟨i,hi⟩
    cases hGate : (compiledTargetWord lam C)[i] with
    | h r =>
      have h : (compiledTargetWord lam C)[j] = .h r := hGate
      rw [targetCompiledGatePadCut_hadamard π split tracks b j r h,List.getElem?_eq_getElem hi,hGate]
      rfl
    | ccz x y z =>
      let op : Fin 3 → Fin (cvqcPrivate6_Width lam C) := ![x,y,z]
      have h : (compiledTargetWord lam C)[j] = .ccz (op 0) (op 1) (op 2) := hGate
      rw [targetCompiledGatePadCut_ccz π split tracks b j op h,List.getElem?_eq_getElem hi,hGate]
      rfl
  · rw [targetCompiledGatePadCut,dif_neg hi,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)]
    rfl

private noncomputable def cvqcPrivate6_targetGateFreshPadAt {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    (g : Option (RealInstr n)) → cvqcPrivate6_targetGateFreshKeysAt v g →
      Matrix (targetGateFreshBasisAt v g) (targetGateFreshBasisAt v g) ℂ
  | some (.h _), p => packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2)
  | some (.ccz _ _ _), p => targetCCZGateFreshPad π p
  | none, _ => 1

/-- Every original gate's fresh pad matrix acts on its actual prepared
coordinate type, using the same key fields as the compiled tape. -/
noncomputable def targetGateFreshPad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    Matrix (targetGateFreshBasis v lam C i) (targetGateFreshBasis v lam C i) ℂ :=
  cvqcPrivate6_targetGateFreshPadAt π (compiledTargetWord lam C)[i]?
    (cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i) p)

private theorem cvqcPrivate6_targetGateFreshPadAt_reindex {v n : ℕ} (π : Equiv.Perm (Positions v))
    {g g' : Option (RealInstr n)} (e : g = g') (p : cvqcPrivate6_targetGateFreshKeysAt v g) :
    let E := Equiv.cast (congrArg (targetGateFreshBasisAt v) e)
    (cvqcPrivate6_targetGateFreshPadAt π g p).submatrix E.symm E.symm =
      cvqcPrivate6_targetGateFreshPadAt π g' (cast (congrArg (cvqcPrivate6_targetGateFreshKeysAt v) e) p) := by
  cases e
  rfl

theorem targetGateFreshPad_hadamard {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate6_Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let E := Equiv.cast (targetGateFresh_hadamard v i r h)
    let p' : cvqcPrivate6_PadPair v × cvqcPrivate6_PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i r h)) p
    (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm =
      packetPairPadMatrix v π (padComponents _ p'.1) (padComponents _ p'.2) := by
  intro E p'
  have hTag : (compiledTargetWord lam C)[i.val]? = some (.h r) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
  have hMain := cvqcPrivate6_targetGateFreshPadAt_reindex π hTag (cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i) p)
  change (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = _ at hMain
  rw [hMain]
  have hp := cast_cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i) (congrArg (cvqcPrivate6_targetGateFreshKeysAt v) hTag) p
  exact congrArg (fun key : cvqcPrivate6_PadPair v × cvqcPrivate6_PadPair v => packetPairPadMatrix v π
    (padComponents _ key.1) (padComponents _ key.2)) hp

theorem targetGateFreshPad_ccz {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (cvqcPrivate6_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let E := Equiv.cast (targetGateFresh_ccz v i (op 0) (op 1) (op 2) h)
    let p' : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op h)) p
    (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = targetCCZGateFreshPad π p' := by
  intro E p'
  have hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz (op 0) (op 1) (op 2)) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
  have hMain := cvqcPrivate6_targetGateFreshPadAt_reindex π hTag (cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i) p)
  change (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = _ at hMain
  rw [hMain]
  exact congrArg (targetCCZGateFreshPad π)
    (cast_cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i) (congrArg (cvqcPrivate6_targetGateFreshKeysAt v) hTag) p)

/-- The retired pad coordinates of a compiled instruction. -/
def targetGateRetiredKeysAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => UseDiscardedPads (cvqcPrivate6_PadPair v) × TargetCCZInactivePads v
  | _ => Unit

theorem targetGateRetiredKeysAt_actual (v lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    targetReadRetiredPads v lam C i = targetGateRetiredKeysAt v (compiledTargetWord lam C)[i]? := by
  unfold targetReadRetiredPads
  cases (compiledTargetWord lam C)[i]? with
  | none => rfl
  | some g => cases g <;> rfl

noncomputable def targetGateRetiredPadAt {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    (g : Option (RealInstr n)) → targetGateRetiredKeysAt v g →
      Matrix (targetGateRetiredBasisAt v g) (targetGateRetiredBasisAt v g) ℂ
  | some (.ccz _ _ _), p => targetCCZGateRetiredPad π p
  | some (.h _), _ => 1
  | none, _ => 1

/-- Each gate retires precisely the original unconsumed pad fields. -/
noncomputable def targetGateRetiredPad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (i : ℕ) (p : targetReadRetiredPads v lam C i) :
    Matrix (targetGateRetiredBasis v lam C i) (targetGateRetiredBasis v lam C i) ℂ :=
  targetGateRetiredPadAt π (compiledTargetWord lam C)[i]? (cast (targetGateRetiredKeysAt_actual v lam C i) p)

private theorem cvqcPrivate6_targetGateRetiredPadAt_reindex {v n : ℕ} (π : Equiv.Perm (Positions v))
    {g g' : Option (RealInstr n)} (e : g = g') (p : targetGateRetiredKeysAt v g) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) e)
    (targetGateRetiredPadAt π g p).submatrix E.symm E.symm =
      targetGateRetiredPadAt π g' (cast (congrArg (targetGateRetiredKeysAt v) e) p) := by
  cases e
  rfl

/-- The canonical carried CCZ retired pad includes exactly both original
fields produced by the reindexed local pad history. -/
theorem targetGateRetiredPad_ccz {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    {i : ℕ} {x y z : Fin (cvqcPrivate6_Width lam C)} (h : (compiledTargetWord lam C)[i]? = some (.ccz x y z))
    (p : targetReadRetiredPads v lam C i) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) h)
    let key := cast ((targetGateRetiredKeysAt_actual v lam C i).trans (congrArg (targetGateRetiredKeysAt v) h)) p
    (targetGateRetiredPad π i p).submatrix E.symm E.symm = targetCCZGateRetiredPad π key :=
  (cvqcPrivate6_targetGateRetiredPadAt_reindex π h (cast (targetGateRetiredKeysAt_actual v lam C i) p)).trans
    (congrArg (targetCCZGateRetiredPad π)
      (cast_cast (targetGateRetiredKeysAt_actual v lam C i) (congrArg (targetGateRetiredKeysAt v) h) p))

theorem targetGateRetiredPad_hadamard {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    {i : ℕ} {x : Fin (cvqcPrivate6_Width lam C)} (h : (compiledTargetWord lam C)[i]? = some (.h x))
    (p : targetReadRetiredPads v lam C i) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) h)
    (targetGateRetiredPad π i p).submatrix E.symm E.symm = 1 :=
  cvqcPrivate6_targetGateRetiredPadAt_reindex π h (cast (targetGateRetiredKeysAt_actual v lam C i) p)

/-- The independent original fresh keys act as a tensor in compiled
order, including both members of every unopened gadget. -/
noncomputable def targetGateFuturePad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    (i h : ℕ) → targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h →
      Matrix (targetGateFutureBasis v lam C i h) (targetGateFutureBasis v lam C i h) ℂ
  | _,0,_ => 1
  | i,h+1,p => targetGateFreshPad π split tracks b i p.1 ⊗ₖ targetGateFuturePad π split tracks b (i+1) h p.2

/-- The same original fresh key fields are available for every strict
refinement and every trap permutation. -/
def targetGateFreshRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ) :
    (targetCompiledGatePadCut π split tracks b i).Fresh ≃
      (targetCompiledGatePadCut π' split tracks d i).Fresh :=
  (Equiv.cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i)).trans
    (Equiv.cast (cvqcPrivate6_targetGateFreshKeysAt_actual π' split tracks d i)).symm

/-- The fresh-key equivalence only transports the type of the same
original key fields. -/
theorem targetGateFreshRefinementEquiv_apply_cast {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ)
    (h : (targetCompiledGatePadCut π split tracks b i).Fresh = (targetCompiledGatePadCut π' split tracks d i).Fresh)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    targetGateFreshRefinementEquiv π π' split tracks b d i p = cast h p := by
  change cast _ (cast _ p) = cast h p
  simp only [cast_cast]

/-- Reuse the original fresh key tape under another choice of saved
strict reports, preserving every packet key in chronological order. -/
def targetGateFutureRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) :
    (i h : ℕ) → targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h ≃
      targetFreshPadSuffix (targetCompiledGatePadCut π' split tracks d) i h
  | _,0 => Equiv.refl Unit
  | i,h+1 => (targetGateFreshRefinementEquiv π π' split tracks b d i).prodCongr
      (targetGateFutureRefinementEquiv π π' split tracks b d (i+1) h)

theorem targetGateFreshPad_refinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    targetGateFreshPad π split tracks b i p =
      targetGateFreshPad π split tracks d i (targetGateFreshRefinementEquiv π π split tracks b d i p) := by
  let eB := Equiv.cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks b i)
  let eD := Equiv.cast (cvqcPrivate6_targetGateFreshKeysAt_actual π split tracks d i)
  let P := cvqcPrivate6_targetGateFreshPadAt π (compiledTargetWord lam C)[i]?
  change P (eB p) = P (eD (eD.symm (eB p)))
  rw [eD.apply_symm_apply]

/-- The whole unopened physical bank is padded by the same operator
under each strict refinement of the original reports. -/
theorem targetGateFuturePad_refinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i h : ℕ)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h) :
    targetGateFuturePad π split tracks b i h p =
      targetGateFuturePad π split tracks d i h (targetGateFutureRefinementEquiv π π split tracks b d i h p) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    exact congrArg₂ (· ⊗ₖ ·) (targetGateFreshPad_refinementEquiv π split tracks b d i p.1) (ih (i+1) p.2)

/-- The carried retired keys are recorded at the same whole-gate
boundaries as their corresponding physical ciphertext packets. -/
def targetGatePastKeys (v lam : ℕ) (C : TargetCircuit) : ℕ → Type
  | 0 => Unit
  | i+1 => targetReadRetiredPads v lam C i × targetGatePastKeys v lam C i

noncomputable def targetGatePastPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (T : Matrix R R ℂ) :
    (i : ℕ) → targetGatePastKeys v lam C i → Matrix (targetGatePastBasis v lam C R i) (targetGatePastBasis v lam C R i) ℂ
  | 0,_ => T
  | i+1,p => targetGateRetiredPad π i p.1 ⊗ₖ targetGatePastPad π T i p.2

/-- At a whole-gate boundary, encrypt the original live bank, unopened
resources and retired packets in their continued joint chart. -/
noncomputable def targetGateBoundaryPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) (T : Matrix R R ℂ)
    (keys : Fin (cvqcPrivate6_Width lam C) → cvqcPrivate6_PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i))
    (past : targetGatePastKeys v lam C i) :
    Matrix (TargetGateBoundaryBasis v lam C R i) (TargetGateBoundaryBasis v lam C R i) ℂ :=
  packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ
    (targetGateFuturePad π split tracks b i _ future ⊗ₖ targetGatePastPad π T i past)

private theorem cvqcPrivate6_targetGateFuturePad_reindexLength {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) {h j : ℕ} (e : h = j)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h) :
    let E := Equiv.cast (congrArg (targetGateFutureBasis v lam C i) e)
    (targetGateFuturePad π split tracks b i h p).submatrix E.symm E.symm =
      targetGateFuturePad π split tracks b i j (cast (congrArg (targetFreshPadSuffix
        (targetCompiledGatePadCut π split tracks b) i) e) p) := by
  cases e
  rfl

/-- At a gate input, opening one fresh packet block is exactly a change
of product coordinates in the original joint pad matrix. -/
theorem targetGateBoundaryPad_open {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (T : Matrix R R ℂ)
    (keys : Fin (cvqcPrivate6_Width lam C) → cvqcPrivate6_PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (past : targetGatePastKeys v lam C i) :
    let E := targetGateBoundaryOpen R (v := v) i
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    (targetGateBoundaryPad π split tracks b i T keys future past).submatrix E.symm E.symm =
      packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ (targetGateFreshPad π split tracks b i expanded.1 ⊗ₖ
        (targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past)) := by
  intro E expanded
  let e := Equiv.cast (congrArg (targetGateFutureBasis v lam C i.val) (targetGateRemaining_succ i))
  have h := cvqcPrivate6_targetGateFuturePad_reindexLength π split tracks b i (targetGateRemaining_succ i) future
  ext a d
  have he (x : RegisterBasis v (cvqcPrivate6_Width lam C) × targetGateFreshBasis v lam C i × TargetGateOutside v lam C R i) :
      E.symm x = (x.1,e.symm (x.2.1,x.2.2.1),x.2.2.2) := rfl
  have ht := congrArg (fun K => K (a.2.1,a.2.2.1) (d.2.1,d.2.2.1)) h
  change targetGateFuturePad π split tracks b i _ future (e.symm (a.2.1,a.2.2.1)) (e.symm (d.2.1,d.2.2.1)) =
    (targetGateFreshPad π split tracks b i expanded.1 ⊗ₖ targetGateFuturePad π split tracks b (i.val+1) _ expanded.2)
      (a.2.1,a.2.2.1) (d.2.1,d.2.2.1) at ht
  simp only [Matrix.submatrix_apply,targetGateBoundaryPad,he,Matrix.kroneckerMap_apply,ht,mul_assoc]

/-- Closing one original gate retains the packet pads of its actual
live output and moves only the new retired factor into the past bank. -/
theorem targetGateBoundaryPad_close {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (T : Matrix R R ℂ)
    (keys : Fin (cvqcPrivate6_Width lam C) → cvqcPrivate6_PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1)
      ((compiledTargetWord lam C).length-(i.val+1)))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let E := targetGateBoundaryClose R (v := v) i
    (targetGateBoundaryPad π split tracks b (i.val+1) T keys future (new,past)).submatrix E E =
      packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ (targetGateRetiredPad π i new ⊗ₖ
        (targetGateFuturePad π split tracks b (i.val+1) _ future ⊗ₖ targetGatePastPad π T i past)) := by
  intro E
  ext a d
  have he (x : RegisterBasis v (cvqcPrivate6_Width lam C) × targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i) :
      E x = (x.1,x.2.2.1,x.2.1,x.2.2.2) := rfl
  let fresh := targetGateFuturePad π split tracks b (i.val+1) _ future
  let keep := targetGateRetiredPad π i new
  let previous := targetGatePastPad π T i past
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  rw [Matrix.submatrix_apply,he,he]
  change data a.1 d.1 * (fresh a.2.2.1 d.2.2.1 * (keep a.2.1 d.2.1 * previous a.2.2.2 d.2.2.2)) =
    data a.1 d.1 * (keep a.2.1 d.2.1 * (fresh a.2.2.1 d.2.2.1 * previous a.2.2.2 d.2.2.2))
  ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZOpenedPads


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate7_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate7_PadPair (v : ℕ) := Report v × Report v

/-- The literal six incoming and original auxiliary pad fields of one
compiled CCZ, using three named live operands and its own fresh bank. -/
def targetCCZSelectedGateKeys {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) :
    (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v) :=
  Sum.elim (Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand)) (padComponents _ ∘ fresh.2)

theorem targetCCZSelectedGateKeys_fresh {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) :
    targetCCZPhysicalFreshPads (targetCCZSelectedGateKeys operand old fresh) = fresh := by
  apply Prod.ext
  · funext j
    change (padComponents (Positions v)).symm (Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (j.castAdd 3)) = _
    rw [Fin.append_left]
    exact (padComponents (Positions v)).symm_apply_apply _
  · funext r
    exact (padComponents (Positions v)).symm_apply_apply _

theorem targetCCZSelectedGateKeys_old {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) (j : Fin 3) :
    targetCCZSelectedGateKeys operand old fresh (.inl (Fin.natAdd 3 j)) = old (operand j) := by
  change Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.natAdd 3 j) = _
  rw [Fin.append_right]
  rfl

private theorem cvqcPrivate7_targetCCZSelectedGateKeys_working {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (b : UseDecodedRecord) :
    let p := targetCCZOriginalUsePads tracks selected (targetCCZSelectedGateKeys operand old fresh)
    nativeUseBoundaryWorkingKeys split tracks π p b 0 = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) := by
  intro p
  funext r
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_zero,targetCCZOriginalUsePads_keys]
  change Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.ofNat 6 r.val) = _
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt)

private theorem cvqcPrivate7_targetCCZEmptyLowerPad_entry {v : ℕ} (π : Equiv.Perm (Positions v)) (key : RegisterKeys v 0)
    (a c : RegisterBasis v 0) : packetBankPadMatrix π key a c = 1 := by
  rw [packetBankPadMatrix_entry_prod,Fin.prod_univ_zero]

/-- Opening the original selected CCZ member transports the canonical
whole-register input pad to its very first native boundary. Every extra
live packet and every unopened member keeps its original mask. -/
theorem targetCCZSelectedRegisterInput_pad {v n : ℕ} {R : Type*} (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v)
    (b : UseDecodedRecord) (T : Matrix R R ℂ) :
    let k := targetCCZSelectedGateKeys operand old fresh
    let p := targetCCZOriginalUsePads tracks selected k
    let E := targetCCZSelectedRegisterInput v operand split tracks selected R
    let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
        k (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => old r.val)
    (packetBankPadMatrix π old ⊗ₖ (targetCCZGateFreshPad π fresh ⊗ₖ T)).submatrix E.symm E.symm =
      nativeUseBoundaryPadMatrix v split tracks π p b 0 (inactive ⊗ₖ (outside ⊗ₖ T)) := by
  intro k p E inactive outside
  let aux := targetCCZLoadedAuxEquiv v split tracks selected
  let work := Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand)
  let focus := selectedRegister operand (Report v)
  let index : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let join := ((Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (Report v)).symm.trans
    (Equiv.arrowCongr index (Equiv.refl (Report v))))
  have hWork : nativeUseBoundaryWorkingKeys split tracks π p b 0 = work :=
    cvqcPrivate7_targetCCZSelectedGateKeys_working operand old fresh π split tracks selected b
  have hAux : (packetBankPadMatrix π (k ∘ Sum.inr)).submatrix aux.symm aux.symm =
      nativeUseResourceTailPadMatrix v split tracks π p 0 10 ⊗ₖ inactive :=
    targetCCZLoadedAuxPad_matrix split tracks π selected k b
  have hFocus := targetPacketBankPadMatrix_focus operand π old
  have hJoin : (packetBankPadMatrix π (padComponents _ ∘ fresh.1) ⊗ₖ packetBankPadMatrix π (old ∘ operand)).submatrix
      join.symm join.symm = packetBankPadMatrix π work :=
    packetBankPadMatrix_append π (padComponents _ ∘ fresh.1) (old ∘ operand)
  ext a c
  let a₀ := E.symm a
  let c₀ := E.symm c
  have hA := targetCCZSelectedRegisterInput_at v operand split tracks selected a₀
  have hC := targetCCZSelectedRegisterInput_at v operand split tracks selected c₀
  change (∀ r, (E a₀).1 (index (.inl r)) = a₀.2.1.1 r) ∧
    (∀ r, (E a₀).1 (index (.inr r)) = a₀.1 (operand r)) ∧
    (E a₀).2.2.2.2 = ((focus a₀.1).2,a₀.2.2) at hA
  change (∀ r, (E c₀).1 (index (.inl r)) = c₀.2.1.1 r) ∧
    (∀ r, (E c₀).1 (index (.inr r)) = c₀.1 (operand r)) ∧
    (E c₀).2.2.2.2 = ((focus c₀.1).2,c₀.2.2) at hC
  have hEa : E a₀ = a := E.apply_symm_apply _
  have hEc : E c₀ = c := E.apply_symm_apply _
  rw [hEa] at hA
  rw [hEc] at hC
  have hAuxA : aux a₀.2.1.2 = (a.2.1,a.2.2.2.1) := by
    have h := targetCCZSelectedRegisterInput_resources v operand split tracks selected a₀
    change ((E a₀).2.1,(E a₀).2.2.2.1) = aux a₀.2.1.2 at h
    rw [E.apply_symm_apply a] at h
    exact h.symm
  have hAuxC : aux c₀.2.1.2 = (c.2.1,c.2.2.2.1) := by
    have h := targetCCZSelectedRegisterInput_resources v operand split tracks selected c₀
    change ((E c₀).2.1,(E c₀).2.2.2.1) = aux c₀.2.1.2 at h
    rw [E.apply_symm_apply c] at h
    exact h.symm
  have hJoinA : join.symm a.1 = (a₀.2.1.1,(focus a₀.1).1) :=
    Prod.ext (funext hA.1) (funext hA.2.1)
  have hJoinC : join.symm c.1 = (c₀.2.1.1,(focus c₀.1).1) :=
    Prod.ext (funext hC.1) (funext hC.2.1)
  have hActive := congrArg (fun M => M a.1 c.1) hJoin
  have hLive := congrArg (fun M => M (focus a₀.1) (focus c₀.1)) hFocus
  have hResources := congrArg (fun M => M (a.2.1,a.2.2.2.1) (c.2.1,c.2.2.2.1)) hAux
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hJoinA,hJoinC] at hActive hLive
  change packetBankPadMatrix π old (focus.symm (focus a₀.1)) (focus.symm (focus c₀.1)) = _ at hLive
  rw [focus.symm_apply_apply,focus.symm_apply_apply] at hLive
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,← hAuxA,← hAuxC,Equiv.symm_apply_apply] at hResources
  rw [hAuxA,hAuxC] at hResources
  let M := nativeUseResourceTailPadMatrix v split tracks π p 0 10
  change packetBankPadMatrix π old a₀.1 c₀.1 *
    ((packetBankPadMatrix π (padComponents _ ∘ fresh.1) a₀.2.1.1 c₀.2.1.1 *
      packetBankPadMatrix π (k ∘ Sum.inr) a₀.2.1.2 c₀.2.1.2) * T a₀.2.2 c₀.2.2) =
    packetBankPadMatrix π (nativeUseBoundaryWorkingKeys split tracks π p b 0) a.1 c.1 *
      (M a.2.1 c.2.1 * (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tracks π p b 0) a.2.2.1 c.2.2.1 *
        (inactive a.2.2.2.1 c.2.2.2.1 * (outside a.2.2.2.2.1 c.2.2.2.2.1 * T a.2.2.2.2.2 c.2.2.2.2.2))))
  rw [hWork,cvqcPrivate7_targetCCZEmptyLowerPad_entry,one_mul,hLive,hResources,← hActive]
  have hOutsideA : a.2.2.2.2.1 = (focus a₀.1).2 := congrArg Prod.fst hA.2.2
  have hOutsideC : c.2.2.2.2.1 = (focus c₀.1).2 := congrArg Prod.fst hC.2.2
  have hRefA : a.2.2.2.2.2 = a₀.2.2 := by
    have hp : (a.2.2.2.2.1,a.2.2.2.2.2) = ((focus a₀.1).2,a₀.2.2) := hA.2.2
    exact (Prod.mk.inj hp).2
  have hRefC : c.2.2.2.2.2 = c₀.2.2 := by
    have hp : (c.2.2.2.2.1,c.2.2.2.2.2) = ((focus c₀.1).2,c₀.2.2) := hC.2.2
    exact (Prod.mk.inj hp).2
  rw [hOutsideA,hOutsideC,hRefA,hRefC]
  simp only [outside,M]
  ac_rfl

/-- The canonical incoming gate pad opens exactly the first native CCZ
input matrix with its literal selected physical member. -/
theorem targetGateCCZInput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (T : Matrix R R ℂ) (keys : Fin (cvqcPrivate7_Width lam C) → cvqcPrivate7_PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (past : targetGatePastKeys v lam C i) :
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let selected := orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    let head : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) expanded.1
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ keys) head
    let p := targetCCZOriginalUsePads tracks selected key
    let inactive := (packetBankPadMatrix π (fun j : Fin 3 × GadgetMemberEndpoint 2 =>
        key (.inr (.gadget j.1 ((!(selected j.1),j.2.1),j.2.2))))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let outside := packetBankPadMatrix π (fun j : OutsideSelection operand => padComponents _ (keys j.val))
    let E := targetGateCCZInput R i (op 0) (op 1) (op 2) hGate operand split tracks selected
    (targetGateBoundaryPad π split tracks b i T keys future past).submatrix E.symm E.symm =
      nativeUseBoundaryPadMatrix v split tracks π p (b.ccz i) 0 (inactive ⊗ₖ (outside ⊗ₖ rest)) := by
  intro operand selected expanded head rest key p inactive outside E
  let opened := targetGateBoundaryOpen R (v := v) i
  let fresh := targetGateFreshPad π split tracks b i expanded.1
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  let castFresh := Equiv.cast (targetGateFresh_ccz v i (op 0) (op 1) (op 2) hGate)
  let move := (Equiv.refl (RegisterBasis v (cvqcPrivate7_Width lam C))).prodCongr
    (castFresh.prodCongr (Equiv.refl (TargetGateOutside v lam C R i)))
  let openedLocal := targetCCZSelectedRegisterInput v operand split tracks selected (TargetGateOutside v lam C R i)
  let P := targetGateBoundaryPad π split tracks b i T keys future past
  have hOpen : P.submatrix opened.symm opened.symm = data ⊗ₖ (fresh ⊗ₖ rest) :=
    targetGateBoundaryPad_open π split tracks b i T keys future past
  have hFresh : fresh.submatrix castFresh.symm castFresh.symm = targetCCZGateFreshPad π head :=
    targetGateFreshPad_ccz π split tracks b i op hGate expanded.1
  have hMoved : (P.submatrix opened.symm opened.symm).submatrix move.symm move.symm =
      data ⊗ₖ (targetCCZGateFreshPad π head ⊗ₖ rest) := by
    rw [hOpen]
    ext a c
    have h := congrArg (fun M => M a.2.1 c.2.1) hFresh
    change fresh (castFresh.symm a.2.1) (castFresh.symm c.2.1) =
      targetCCZGateFreshPad π head a.2.1 c.2.1 at h
    change data a.1 c.1 * (fresh (castFresh.symm a.2.1) (castFresh.symm c.2.1) * rest a.2.2 c.2.2) = _
    rw [h]
    rfl
  calc
    _ = ((P.submatrix opened.symm opened.symm).submatrix move.symm move.symm).submatrix
        openedLocal.symm openedLocal.symm := rfl
    _ = _ := by
      rw [hMoved]
      exact targetCCZSelectedRegisterInput_pad operand split tracks selected π (padComponents _ ∘ keys) head (b.ccz i) rest

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZBoundaryTape


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate8_PadPair (v : ℕ) := Report v × Report v

/-- The local CCZ tape gives the measured words, the new live pads in
the original operand positions, and both original retired groups. -/
theorem targetCCZSelectedGateKeys_cut {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (old : Fin n → cvqcPrivate8_PadPair v) (fresh : TargetCCZPhysicalFreshPads v) :
    let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    let p := targetCCZOriginalUsePads tracks selected key
    let next := (targetCCZCompletePadCut operand split tracks π order b).reindex (old,fresh)
    let localTape := targetCCZLocalPadTableEquiv split tracks π b p
    let outside := fun r : OutsideSelection operand => padComponents _ (old r.val)
    next.1 = (padComponents _).symm ∘ (selectedRegister operand (Pad (Positions v))).symm
      (padComponents _ ∘ localTape.1,outside) ∧
    next.2.1 = localTape.2 ∧
    next.2.2 = fun g (r : GadgetMemberEndpoint 2) => fresh.2 (.gadget g ((!(selected g),r.1),r.2)) := by
  intro selected key p next localTape outside
  have hFresh := targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
  have hKey (i : Fin 3) : key (.inl (Fin.natAdd 3 i)) = padComponents _ (old (operand i)) :=
    targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh i
  have hOriginal := targetCCZCompletePadCut_original operand split tracks π order b key old
  have hData (i : Fin 3) : p.1 (targetCCZIncomingPadSlots i) = old (operand i) := by
    change (padComponents _).symm (key (.inl (Fin.natAdd 3 i))) = _
    rw [hKey i]
    exact (padComponents _).symm_apply_apply _
  have hLive := targetCCZCompletePadCut_live operand split tracks π order b key old hKey
  change padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks π order b).reindex
    (old,targetCCZPhysicalFreshPads key)).1 = _ at hLive
  rw [hFresh] at hLive
  have hLocal : nativeUseBoundaryWorkingKeys split tracks π p b 10 = padComponents _ ∘ localTape.1 := by
    funext j
    change useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p)
      (useWire (Fin.ofNat 6 j.val)) = padComponents _ (localTape.1 j)
    have hj : Fin.ofNat 6 j.val = j.castAdd 3 := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (j.isLt.trans (by decide))
    rw [hj]
    exact (useKeyTables_live split tracks π b.1 b.2.1 b.2.2 p.1 j).symm
  refine ⟨?_,?_,?_⟩
  · change padComponents _ ∘ next.1 = _ at hLive
    rw [hLocal] at hLive
    funext j
    apply (padComponents (Positions v)).injective
    change padComponents _ (next.1 j) =
      padComponents _ ((padComponents _).symm
        ((selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ localTape.1,outside) j))
    rw [Equiv.apply_symm_apply]
    have hj := congrFun hLive j
    by_cases hjUsed : j ∈ Set.range operand
    · obtain ⟨r,rfl⟩ := hjUsed
      rw [selectedRegister_symm_used]
      rwa [LivePreparedRoster.replaceKeys_written] at hj
    · rw [show (selectedRegister operand (Pad (Positions v))).symm
        (padComponents _ ∘ localTape.1,outside) j = outside ⟨j,hjUsed⟩ from
        selectedRegister_symm_unused operand _ _ ⟨j,hjUsed⟩]
      have hAbsent : ¬∃ r, operand r = j := hjUsed
      rwa [LivePreparedRoster.replaceKeys,dif_neg hAbsent] at hj
  · have hSpent := congrArg Prod.snd hOriginal
    change ((targetCCZCompletePadCut operand split tracks π order b).reindex
      (old,targetCCZPhysicalFreshPads key)).2.1 = _ at hSpent
    rw [hFresh] at hSpent
    change next.2.1 = _ at hSpent
    rw [hSpent]
    change (targetCCZMeasuredPadTableEquiv v
      (targetCCZOriginalPadEquiv v operand split tracks π b (old,(fun j => p.1 j.val),p.2)).2.1,
      (targetCCZOriginalPadEquiv v operand split tracks π b (old,(fun j => p.1 j.val),p.2)).2.2) = localTape.2
    rw [targetCCZOriginalPadEquiv_spent v operand split tracks π b old p hData]
    rfl
  · funext g r
    rcases r with ⟨⟨track,port⟩,endpoint⟩
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZContinuedPads


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate9_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate9_PadPair (v : ℕ) := Report v × Report v

/-- The last original CCZ pad, including the lower and unopened keys,
is exactly the next whole-gate boundary pad in its local output chart. -/
theorem targetGateCCZOutput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate9_Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz x y z) (operand : Fin 3 ↪ Fin (cvqcPrivate9_Width lam C))
    (T : Matrix R R ℂ) (live : Fin 3 → cvqcPrivate9_PadPair v) (outside : OutsideSelection operand → Pad (Positions v))
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1)
      ((compiledTargetWord lam C).length-(i.val+1)))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz x y z) :=
      (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
    let keys := (selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ live,outside)
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ future ⊗ₖ targetGatePastPad π T i past
    let retired : UseDiscardedPads (cvqcPrivate9_PadPair v) × TargetCCZInactivePads v :=
      cast (by rw [targetReadRetiredPads,hTag]) new
    let I : Matrix (Fin 3 → GadgetMemberEndpoint 2 → Report v) (Fin 3 → GadgetMemberEndpoint 2 → Report v) ℂ :=
      (packetBankPadMatrix π (fun u : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 u.1 u.2))).submatrix
        (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let E := targetGateCCZOutput R i x y z hGate operand split tracks
    (targetGateBoundaryPad π split tracks b (i.val+1) T ((padComponents _).symm ∘ keys) future (new,past)).submatrix E E =
      targetCCZLocalFinalPad split tracks π live retired.1 (I ⊗ₖ (packetBankPadMatrix π outside ⊗ₖ rest)) := by
  intro hTag keys rest retired I E
  let K := (padComponents (Positions v)).symm ∘ keys
  let opened := targetGateBoundaryClose R (v := v) i
  let chart := targetCCZSelectedRegisterOutput v operand split tracks (TargetGateOutside v lam C R i)
  let move := Equiv.cast (targetGateRetired_ccz v i x y z hGate)
  let P := targetGateBoundaryPad π split tracks b (i.val+1) T K future (new,past)
  let Q := targetCCZLocalFinalPad split tracks π live retired.1 (I ⊗ₖ (packetBankPadMatrix π outside ⊗ₖ rest))
  let old := targetGateRetiredPad π i new
  let next := targetCCZGateRetiredPad π retired
  have hRetired : old.submatrix move.symm move.symm = next := by
    have hProof : targetGateRetired_ccz v i x y z hGate = congrArg (targetGateRetiredBasisAt v) hTag :=
      Subsingleton.elim _ _
    unfold move
    rw [hProof]
    exact targetGateRetiredPad_ccz (C := C) π hTag new
  have hKeys : padComponents _ ∘ K = keys := by funext j; exact (padComponents _).apply_symm_apply _
  have hOpen : P.submatrix opened opened = packetBankPadMatrix π keys ⊗ₖ (old ⊗ₖ rest) := by
    have h := targetGateBoundaryPad_close π split tracks b i T K future new past
    rw [hKeys] at h
    exact h
  have hQ : Q.submatrix chart.symm chart.symm = packetBankPadMatrix π keys ⊗ₖ (next ⊗ₖ rest) :=
    targetCCZSelectedRegisterOutput_pad operand split tracks π live retired.1 retired.2 outside rest
  ext a d
  have he (u : NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand)) :
      E u = opened ((chart u).1,move.symm (chart u).2.1,(chart u).2.2) := rfl
  rw [Matrix.submatrix_apply,he,he]
  have hPEntry := congrArg (fun M => M ((chart a).1,move.symm (chart a).2.1,(chart a).2.2)
    ((chart d).1,move.symm (chart d).2.1,(chart d).2.2)) hOpen
  have hQEntry := congrArg (fun M => M (chart a) (chart d)) hQ
  have hOldEntry := congrArg (fun M => M (chart a).2.1 (chart d).2.1) hRetired
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Equiv.symm_apply_apply] at hPEntry hQEntry hOldEntry
  change P _ _ = Q _ _
  rw [hPEntry,hQEntry,hOldEntry]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGatePadState


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate10_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate10_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The live, unopened, and retired coordinates of the actual uniform
target key tape at an original compiled gate boundary. -/
structure TargetGatePadState {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (i : ℕ) where
  live : Fin (cvqcPrivate10_Width lam C) → Report v × Report v
  future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i (cvqcPrivate10_Last lam C-i)
  past : targetGatePastKeys v lam C i

def TargetGatePadState.openFuture {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (cvqcPrivate10_Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (targetCompiledGatePadCut π split tracks b i).Fresh ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1) (cvqcPrivate10_Last lam C-(i.val+1)) :=
  cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
    (targetGateRemaining_succ i)) s.future

noncomputable def TargetGatePadState.cut {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (cvqcPrivate10_Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (Fin (cvqcPrivate10_Width lam C) → Report v × Report v) × (targetCompiledGatePadCut π split tracks b i).Spent :=
  (targetCompiledGatePadCut π split tracks b i).reindex (s.live,(s.openFuture i).1)

noncomputable def TargetGatePadState.advance {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (cvqcPrivate10_Last lam C)) (s : TargetGatePadState π split tracks b i) : TargetGatePadState π split tracks b (i.val+1) :=
  ⟨(s.cut i).1,(s.openFuture i).2,((targetCompiledGateSpentReadEquiv π split tracks b i (s.cut i).2).2,s.past)⟩

/-- Read the exact pad state at every boundary from one original input
and fresh key tape. Every call advances the actual compiled cut. -/
noncomputable def targetGatePadStateAt {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (p : (Fin (cvqcPrivate10_Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (cvqcPrivate10_Last lam C)) :
    (i : ℕ) → i ≤ cvqcPrivate10_Last lam C → TargetGatePadState π split tracks b i
  | 0, _ => ⟨p.1,p.2,()⟩
  | i+1,h => (targetGatePadStateAt π split tracks b p i ((Nat.le_succ _).trans h)).advance ⟨i,h⟩

noncomputable def TargetGatePadState.matrix {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} {i : ℕ} (s : TargetGatePadState π split tracks b i) (T : Matrix R R ℂ) :
    Matrix (TargetGateBoundaryBasis v lam C R i) (TargetGateBoundaryBasis v lam C R i) ℂ :=
  targetGateBoundaryPad π split tracks b i T s.live s.future s.past

/-- Equality of cuts transports both the actual fresh keys and the full
spent coordinate. The outgoing live table itself requires no cast. -/
theorem targetGatePadCut_reindex_cast {K : Type} {a b : TargetGatePadCut K} (h : a = b)
    (keys : K) (fresh : a.Fresh) :
    let x := a.reindex (keys,fresh)
    (x.1,cast (congrArg TargetGatePadCut.Spent h) x.2) =
      b.reindex (keys,cast (congrArg TargetGatePadCut.Fresh h) fresh) := by
  cases h
  rfl

private theorem cvqcPrivate10_targetOriginalPadTapeEquiv_lengthCast {K : Type} (cut : ℕ → TargetGatePadCut K)
    (i a d : ℕ) (h : a = d) (keys : K) (future : targetFreshPadSuffix cut i a) :
    let out := targetOriginalPadTapeEquiv cut i a (keys,future)
    targetOriginalPadTapeEquiv cut i d (keys,cast (congrArg (targetFreshPadSuffix cut i) h) future) =
      (out.1,cast (congrArg (targetSpentPadSuffix cut i) h) out.2) := by
  cases h
  rfl

noncomputable def TargetGatePadState.remaining {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    {i : ℕ} (s : TargetGatePadState π split tracks b i) :
    (Fin (cvqcPrivate10_Width lam C) → Report v × Report v) ×
      targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i (cvqcPrivate10_Last lam C-i) :=
  targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) i (cvqcPrivate10_Last lam C-i) (s.live,s.future)

theorem TargetGatePadState.remaining_advance {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (cvqcPrivate10_Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (s.remaining.1,cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) s.remaining.2) =
      ((s.advance i).remaining.1,(s.cut i).2,(s.advance i).remaining.2) :=
  (cvqcPrivate10_targetOriginalPadTapeEquiv_lengthCast (targetCompiledGatePadCut π split tracks b) i.val
    (cvqcPrivate10_Last lam C-i.val) ((cvqcPrivate10_Last lam C-(i.val+1))+1) (targetGateRemaining_succ i) s.live s.future).symm

theorem TargetGatePadState.remaining_live_final {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (s : TargetGatePadState π split tracks b (cvqcPrivate10_Last lam C)) :
    s.remaining.1 = s.live := by
  unfold TargetGatePadState.remaining
  have h {h : ℕ} (e : h = 0)
      (f : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (cvqcPrivate10_Last lam C) h) :
      (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) (cvqcPrivate10_Last lam C) h (s.live,f)).1 = s.live := by
    cases e
    rfl
  exact h (Nat.sub_self _) s.future

theorem targetGatePadStateAt_remaining_live {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (p : (Fin (cvqcPrivate10_Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (cvqcPrivate10_Last lam C))
    (i : ℕ) (hi : i ≤ cvqcPrivate10_Last lam C) :
    (targetGatePadStateAt π split tracks b p i hi).remaining.1 =
      (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) 0 (cvqcPrivate10_Last lam C) p).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin (cvqcPrivate10_Last lam C) := ⟨i,hi⟩
    let s := targetGatePadStateAt π split tracks b p i j.isLt.le
    change (s.advance j).remaining.1 = _
    have h := congrArg Prod.fst (s.remaining_advance j)
    change s.remaining.1 = (s.advance j).remaining.1 at h
    exact h.symm.trans (ih j.isLt.le)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalBornTape


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open NativeFixedTranscript
open scoped Matrix Classical

private noncomputable instance cvqcPrivate11_instFintypeTargetReadRetiredPads (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : Fintype (targetReadRetiredPads v lam C k) := by
  unfold targetReadRetiredPads
  split
  · letI : Fintype (TargetCCZInactivePads v) := Pi.instFintype
    exact inferInstance
  · exact inferInstanceAs (Fintype Unit)

private noncomputable instance cvqcPrivate11_targetRetiredPadSuffixFintype (retired : ℕ → Type) [∀ k, Fintype (retired k)] :
    ∀ k h, Fintype (TargetRetiredPadSuffix retired k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd _ _ inferInstance (cvqcPrivate11_targetRetiredPadSuffixFintype retired (k+1) h)

abbrev OriginalTargetPadTape {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :=
  (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
    targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length

abbrev OriginalTargetResidualPads (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :=
  (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) ×
    TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (compiledTargetWord lam C).length

private theorem cvqcPrivate11_targetReadPadWidth_pos {v lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (hk : k < (targetReadRounds lam C).length) : 0 < targetReadPadWidth v lam C k := by
  rw [targetReadPadWidth,List.getElem?_eq_getElem hk]
  cases (targetReadRounds lam C)[k] with
  | hadamard i => simp only [targetRoundPadWidth]; positivity
  | terminalZ i => simp only [targetRoundPadWidth]; positivity
  | ccz i s =>
    simp only [targetRoundPadWidth]
    unfold NativeUseGroup.width
    split <;> positivity

/-- Complete clipped replies in a nonempty target suffix force the
actual prover schedule to reach the end of that suffix. -/
theorem targetNativeReadClock_complete_of_reportWidth {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (start cap : ℕ) (hCount : 0 < (targetReadRounds lam C).length)
    (hWidth : ∀ j < (targetReadRounds lam C).length,
      targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) :
    start+(targetReadRounds lam C).length ≤ P.steps.length := by
  by_contra hLen
  let j := P.steps.length-start
  have hj : j < (targetReadRounds lam C).length := by
    dsimp only [j]
    omega
  have hMissing : P.steps[start+j]? = none := List.getElem?_eq_none_iff.mpr (by
    dsimp only [j]
    omega)
  have hw := hWidth j hj
  have hPos := cvqcPrivate11_targetReadPadWidth_pos (v := v) hj
  rw [nativePacketProverStep,hMissing] at hw
  change targetReadPadWidth v lam C j ≤ min cap 0 at hw
  omega

/-- A branch with all its original clipped reports wide enough contains
every scheduled prover step in the target suffix. -/
theorem targetNativePauliPath_widths_imply_steps_length {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hStart : start ≤ P.steps.length) :
    let count := (targetReadRounds lam C).length
    let R := targetNativePauliPath_adaptive π cap b output P next start a tr
    (∀ k < count, targetReadPadWidth v lam C k ≤ ((List.ofFn (R.raw k)).take cap).length) →
      start+count ≤ P.steps.length := by
  intro count R hWidth
  by_contra hLen
  let k := P.steps.length-start
  have hk : k < count := by omega
  have hMissing : P.steps[start+k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  have hEmpty : R.step k = ⟨[],[],[]⟩ := by
    change (NativePacketPathFields.adaptive P next start count a tr).step k = _
    rw [NativePacketPathFields.adaptive_step P next start count a tr k hk,hMissing]
    rfl
  have hRaw := hWidth k hk
  have hMeasure := cvqcPrivate11_targetReadPadWidth_pos (v := v) hk
  rw [List.length_take,List.length_ofFn,hEmpty] at hRaw
  simp at hRaw
  omega

/-- The complete original target key average on one literal adaptive
prover transcript is the joint chronological Pauli diagonal with the
original retained work and retired packet pads. The hypotheses identify
the physical pad operator by its original local transports. -/
theorem targetNativePauliPath_bornReplay_directOriginalTape {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (pads : OriginalTargetPadTape π split tracks b → ∀ k, Matrix (B k) (B k) ℂ)
    (terminal : OriginalTargetResidualPads v lam C hOut → ∀ k, Matrix (B k) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) (ψ : B 0 → ℂ) :
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    (∀ k, k < count → (W k)ᴴ * W k = 1) →
    (∀ p, loadedPadTransportAlong (targetReadPadWidth v lam C) B W U (pads p) (terminal (E p).2) 0 count (E p).1) →
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        (nativePacketDirectTwirledSuffix (targetReadPadWidth v lam C) path.step path.msg path.raw path.select
          path.accept U (fun k => (W k)ᴴ) (terminal s) 0 count G ψ).trace.re := by
  intro count path E hW hLocal
  have h := path.bornReplay_directEquivOriginalPads W U 0 count E pads terminal
    (fun j _ hj => hW j (by simpa only [Nat.zero_add] using hj)) hLocal G ψ
  have hRecords : path.records 0 count = adaptiveRecords P next start count a tr :=
    targetNativePauliPath_adaptive_records π cap b output P next start a tr hLen
  simpa only [adaptivePath_eq_replay,hRecords] using h

theorem targetNativePauliPath_bornReplay_originalTape {v lam : ℕ} {C : TargetCircuit}
    {A B : ℕ → Type*} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (physical : ∀ k, NativeMeasuredWord (targetReadPadWidth v lam C k) × A k ≃ Qubits P.n)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (pads : OriginalTargetPadTape π split tracks b → ∀ k, Matrix (B k) (B k) ℂ)
    (terminal : OriginalTargetResidualPads v lam C hOut → ∀ k, Matrix (B k) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) (ψ : B 0 → ℂ) :
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    (∀ k, k < count → (W k)ᴴ * W k = 1) →
    (∀ p, loadedPadTransportAlong (targetReadPadWidth v lam C) B W U (pads p) (terminal (E p).2) 0 count (E p).1) →
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        (nativePacketTwirledSuffix (targetReadPadWidth v lam C) path.step path.msg path.raw path.select physical
          path.accept U (fun k => (W k)ᴴ) (terminal s) 0 count G ψ).trace.re := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using targetNativePauliPath_bornReplay_directOriginalTape hOut π
    split tracks cap b output P next start a tr hLen W U pads terminal G ψ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZBornPath


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate12_ReadWord (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

/-- Read exactly the original arbitrary prover reports in this selected
target CCZ block, with the actual strict fibre attached to each group. -/
noncomputable def targetCCZNativeReadPath {v ambient : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (fields : NativePacketPathFields ambient) :
    NativePacketReadPath ambient (nativeUseLayerGroupWidth v) :=
  fields.readPath
    (fun k => targetCCZGroupNativeSelector v (nativeUseLayerGroup k) cap)
    (fun k => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))

/-- The CCZ path preserves the literal messages and complete original
responses of all ten arbitrary prover steps. -/
theorem targetCCZNativeReadPath_adaptive_records {v : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (P : Prover) (next : Transcript → Str)
    (start : ℕ) (a : Path P start 10) (tr : Transcript) (hLen : start+10 ≤ P.steps.length) :
    (targetCCZNativeReadPath cap π b (NativePacketPathFields.adaptive P next start 10 a tr)).records 0 10 =
      adaptiveRecords P next start 10 a tr :=
  NativePacketPathFields.adaptive_readPath_records P next start 10 a tr hLen
    (fun k => targetCCZGroupNativeSelector v (nativeUseLayerGroup k) cap)
    (fun k => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))

private abbrev cvqcPrivate12_CCZMask (v k : ℕ) := cvqcPrivate12_ReadWord v k × cvqcPrivate12_ReadWord v k

theorem targetCCZNativeReadPath_passes {v ambient : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (fields : NativePacketPathFields ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (p : OriginalUsePads v) :
    let path := targetCCZNativeReadPath cap π b fields
    let E := targetCCZPauliPadTapeEquiv split tracks π b
    let width (s : Fin 10) := (fields.step s).outW.length
    let raw (s : Fin 10) : Qubits (width s) := fields.raw s
    path.passes 0 10 (E p).2.1 ↔
      decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
        (targetCCZNativeRawTape v cap width raw) = some b := by
  intro path E width raw
  let table := (targetCCZLocalPadTableEquiv split tracks π b p).2.1
  let masks (s : Fin 10) := Equiv.cast (congrArg (cvqcPrivate12_CCZMask v) (Nat.zero_add s.val).symm) (table s)
  change path.passes 0 10 (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10 masks) ↔ _
  rw [path.passes_table]
  let select : Fin 3 ↪ Fin 3 := Function.Embedding.refl _
  let keys := fun j => p.1 (targetCCZIncomingPadSlots j)
  have hData : ∀ j, p.1 (targetCCZIncomingPadSlots j) = keys (select j) := fun _ => rfl
  refine Iff.trans (forall_congr' (fun s => ?_))
    (targetCCZPadCut_accept select split tracks π b keys p hData cap width raw).symm
  have hPad : ((targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)).2.1 s =
      table s := by
    change targetCCZMeasuredPadTableEquiv v
      (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2.1 s = _
    rw [targetCCZOriginalPadEquiv_spent v select split tracks π b keys p hData]
    rfl
  rw [hPad]
  have hCast {a d : ℕ} (e : a = d) (mask : cvqcPrivate12_CCZMask v a) :
      path.select d (path.raw d) + ((Equiv.cast (congrArg (cvqcPrivate12_CCZMask v) e)) mask).1 ∈ path.accept d ↔
        path.select a (path.raw a) + mask.1 ∈ path.accept a := by cases e; rfl
  exact hCast (Nat.zero_add s.val).symm (table s)

/-- The ten complete original physical replies preserve precisely the
Born weight of their chronological Pauli diagonals after averaging the
actual reindexed CCZ mask tape. The original kept and retired pads and
the arbitrary outside state remain available in all response operators. -/
theorem targetCCZNativeOriginalPad_bornPath {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] {A : ℕ → Type*} [∀ k, Fintype (A k)]
    (cap : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (fields : NativePacketPathFields ambient) (physical : ∀ k, cvqcPrivate12_ReadWord v k × A k ≃ Qubits ambient)
    (live : Fin 3 → Report v × Report v) (retired : UseDiscardedPads (Report v × Report v))
    (T : Matrix R R ℂ)
    (G : Matrix (Qubits ambient) (TargetCCZPauliRegister v split tracks R 0) ℂ)
    (ψ : TargetCCZPauliRegister v split tracks R 0 → ℂ) :
    let path := targetCCZNativeReadPath cap π b fields
    let E := targetCCZPauliPadTapeEquiv split tracks π b
    let W := targetCCZPauliPrepareAt (R := R) v split tracks
    let U := targetCCZPauliClearAt (R := R) v split tracks π b
    let terminal := targetCCZPauliFinalPadAt split tracks π live retired T
    let raw := targetCCZNativeRawTape v cap (fun s => (fields.step s).outW.length) (fun s => fields.raw s)
    let fits := ∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ ((List.ofFn (fields.raw s)).take cap).length
    (Fintype.card (FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) : ℝ)⁻¹ *
      (∑ masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10,
        let original := E.symm (live,masks,retired)
        if fits ∧ decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original) raw = some b then
          bornWeight ((path.records 0 10).foldl replayRecord
            (G *ᵥ (targetCCZPauliPadAt split tracks π b original T 0 *ᵥ ψ))) else 0) =
    if fits then (nativePacketTwirledSuffix (nativeUseLayerGroupWidth v) path.step path.msg path.raw path.select physical path.accept
      U (fun k => (W k)ᴴ) terminal 0 10 G ψ).trace.re else 0 := by
  intro path E W U terminal raw fits
  by_cases hFit : fits <;>
    simp only [hFit,true_and,false_and,if_true,if_false,Finset.sum_const_zero,mul_zero]
  let original (masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) := E.symm (live,masks,retired)
  have hAccept (masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) :
      path.passes 0 10 masks ↔ decodeNativeUse split tracks π (originalNativeUseAux (original masks))
          (originalNativeUseKeys (original masks)) raw = some b := by
    have h := targetCCZNativeReadPath_passes cap π b fields split tracks (original masks)
    dsimp only at h
    rw [show targetCCZPauliPadTapeEquiv split tracks π b (original masks) = (live,masks,retired)
      from E.apply_symm_apply _] at h
    exact h
  refine Eq.trans ?_ (path.bornReplay_originalPads physical W U terminal 0 10
    (fun masks => targetCCZPauliPadAt split tracks π b (original masks) T)
    (fun k _ hk => targetCCZPauliPrepareAt_unitary v split tracks k hk)
    (fun masks => by
      have h := targetCCZPauliPadTransportAlong split tracks π b (original masks) T
      change let q := E (original masks); _ at h
      rw [show E (original masks) = (live,masks,retired) from E.apply_symm_apply _] at h
      exact h)
    G ψ)
  apply congrArg ((Fintype.card (FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro masks _
  exact if_congr (hAccept masks).symm rfl rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZStrictMass


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate13_W (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

/-- The clear target bank with all of the originally preloaded
resources still present at this chronological CCZ boundary. -/
noncomputable def targetCCZLoadedFromBare {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (k : ℕ) (ψ : NativeUseBareTime v k R → ℂ) :
    TargetCCZPauliRegister v split tracks R k → ℂ :=
  nativeUseFutureTensor v split tracks b (nativeUseBareStage k) ψ

private theorem cvqcPrivate13_targetCCZFutureTensor_cast {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) {s t : Fin 11} (e : s = t)
    (ψ : NativeUseBareRegister v s R → ℂ) :
    nativeUseFutureTensor v split tracks b s ψ ∘ (Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) e)).symm =
      nativeUseFutureTensor v split tracks b t (ψ ∘ (Equiv.cast (congrArg (fun j => NativeUseBareRegister v j R) e)).symm) := by
  cases e
  rfl

private theorem cvqcPrivate13_targetCCZLabel_cast {v a d : ℕ} (e : a = d) (q : ∀ k, cvqcPrivate13_W v k × cvqcPrivate13_W v k) :
    (Equiv.cast (congrArg (fun k => cvqcPrivate13_W v k × cvqcPrivate13_W v k) e)) (q a) = q d := by
  cases e
  rfl

private theorem cvqcPrivate13_targetCCZLoadedFromBare_step {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (w : cvqcPrivate13_W v s)
    (ψ : NativeUseBareTime v s R → ℂ) :
    (fun x => (targetCCZPauliClearAt v split tracks π b s *ᵥ targetCCZLoadedFromBare v split tracks b s ψ) (w,x)) =
      targetCCZLoadedFromBare v split tracks b (s.val+1)
        (nativeUseBareCorrectionAt v split tracks b s *ᵥ
          (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))) := by
  let E (t : Fin 11) := NativeUseRegister v split tracks t R
  let B (t : Fin 11) := NativeUseBareRegister v t R
  let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
  let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
  let I := Equiv.cast (congrArg E before)
  let J := Equiv.cast (congrArg E after)
  let IB := Equiv.cast (congrArg B before)
  let JB := Equiv.cast (congrArg B after)
  let ψ' := ψ ∘ IB.symm
  let f := nativeUseFutureTensor v split tracks b s.castSucc ψ'
  let P := nativeUsePlacedDecodedPrepare (Ref := R) v split tracks π s b
  let U := nativeUseBarePrepare (Ref := R) v split tracks π b s
  let F := (nativeUseBareFrame (Ref := R) v split tracks b s)ᴴ
  let cut := measuredWordSlice w *ᵥ (U *ᵥ ψ')
  have hBefore : targetCCZLoadedFromBare v split tracks b s ψ ∘ I.symm = f :=
    cvqcPrivate13_targetCCZFutureTensor_cast v split tracks b before ψ
  have hRead : targetCCZPauliClearAt (R := R) v split tracks π b s = P.submatrix ((Equiv.refl _).prodCongr J) I := by
    unfold targetCCZPauliClearAt
    rw [dif_pos s.isLt]
    rfl
  have hReduced : (nativeUseBareCorrectionAt v split tracks b s *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))) ∘ JB.symm = F *ᵥ cut := by
    have hP : nativeUseBarePrepareAt (Ref := R) v split tracks π b s = U.submatrix ((Equiv.refl (cvqcPrivate13_W v s)).prodCongr JB) IB := rfl
    have hF : nativeUseBareCorrectionAt (Ref := R) v split tracks b s = F.submatrix JB JB := rfl
    rw [hP,hF,Matrix.submatrix_mulVec_equiv]
    have hr : (measuredWordSlice (A := NativeUseBareTime v (s.val+1) R) w *ᵥ
        (U.submatrix ((Equiv.refl (cvqcPrivate13_W v s)).prodCongr JB) IB *ᵥ ψ)) ∘ JB.symm = cut := by
      funext t
      change (measuredWordSlice (A := NativeUseBareTime v (s.val+1) R) w *ᵥ
        (U.submatrix ((Equiv.refl (cvqcPrivate13_W v s)).prodCongr JB) IB *ᵥ ψ)) (JB.symm t) =
          (measuredWordSlice (A := NativeUseBareRegister v s.succ R) w *ᵥ (U *ᵥ ψ')) t
      rw [nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply,ψ']
      rfl
    rw [hr,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  apply (Equiv.arrowCongr J (Equiv.refl ℂ)).injective
  change (fun x => (targetCCZPauliClearAt (R := R) v split tracks π b s *ᵥ
    targetCCZLoadedFromBare v split tracks b s ψ) (w,J.symm x)) = _
  rw [hRead]
  have hShift : (fun x => ((P.submatrix ((Equiv.refl _).prodCongr J) I) *ᵥ
      targetCCZLoadedFromBare v split tracks b s ψ) (w,J.symm x)) = (fun x => (P *ᵥ f) (w,x)) := by
    funext x
    rw [Matrix.submatrix_mulVec_equiv,hBefore]
    simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply]
  rw [hShift]
  change (fun x => (P *ᵥ f) (w,x)) =
    targetCCZLoadedFromBare v split tracks b (s.val+1) _ ∘ J.symm
  rw [targetCCZLoadedFromBare,cvqcPrivate13_targetCCZFutureTensor_cast v split tracks b after,hReduced]
  funext x
  have h := congrFun (nativeUsePlacedDecodedStep_futureTensor v split tracks π b s ψ' w) x
  simpa only [nativeMeasuredWordSlice_mulVec,P,f,F,cut,U] using h

/-- The actual loaded CCZ clear suffix equals the original on-demand
instrument, with unopened resource amplitudes kept until their cut. -/
theorem targetCCZStrictLoadedSuffix_eq_bare {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : ∀ k, cvqcPrivate13_W v k × cvqcPrivate13_W v k) (k h : ℕ) (hK : k+h ≤ 10)
    (y : NativeUseBareBranchWords v π b k h) (ψ : NativeUseBareTime v k R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let mask := fun k => (q k).1
    let tape := futureUseMasksEquiv m k h (fun j => q (k+j.val))
    loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0) (nativeUseBareAccept v π b)
      k h tape y (targetCCZLoadedFromBare v split tracks b k ψ) =
        targetCCZLoadedFromBare v split tracks b (physicalReadPathEnd k h)
          (nativeUseBareBranchMatrix v split tracks π b mask k h hK y *ᵥ ψ) := by
  intro m V mask tape
  induction h generalizing k with
  | zero =>
    change targetCCZLoadedFromBare v split tracks b k ψ = targetCCZLoadedFromBare v split tracks b k (1 *ᵥ ψ)
    rw [Matrix.one_mulVec]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let w : cvqcPrivate13_W v k := (y.1 : cvqcPrivate13_W v k)+(q k).1
    let ψ' := nativeUseBareCorrectionAt v split tracks b s *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))
    have hTail : tape.2 = futureUseMasksEquiv m (k+1) h (fun j => q (k+1+j.val)) := by
      dsimp only [tape,futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext j
      let e : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
      change (Equiv.cast (congrArg (fun k => cvqcPrivate13_W v k × cvqcPrivate13_W v k) e)) (q (k+j.succ.val)) = q (k+1+j.val)
      exact cvqcPrivate13_targetCCZLabel_cast e q
    rw [loadedSuffixPlain,nativeUseBareBranchMatrix]
    dsimp only
    rw [hTail,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have hStep : (fun x => (targetCCZPauliClearAt v split tracks π b k *ᵥ targetCCZLoadedFromBare v split tracks b k ψ) (w,x)) =
          targetCCZLoadedFromBare v split tracks b (k+1) ψ' := by
      exact cvqcPrivate13_targetCCZLoadedFromBare_step v split tracks π b s w ψ
    rw [show tape.1.1 = (q k).1 from rfl]
    refine (congrArg (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0)
      (nativeUseBareAccept v π b) (k+1) h _ y.2) ?_).trans (ih (k+1) (by omega) y.2 ψ')
    rw [← hStep]
    funext x
    exact nativeMeasuredWordSlice_mulVec _ _ x

private theorem cvqcPrivate13_targetCCZLoadedFromBare_end_mass {R : Type*} [Fintype R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (ψ : NativeUseBareTime v 10 R → ℂ) :
    nativePlainMass (targetCCZLoadedFromBare v split tracks b 10 ψ) = nativePlainMass ψ := by
  have he := nativeUseFutureTensor_canonical v split tracks b (10 : Fin 11) ψ
  dsimp only at he
  change nativePlainMass (nativeUseFutureTensor v split tracks b (10 : Fin 11) ψ) = _
  rw [he]
  let e := nativeUseFutureEquiv v split tracks (10 : Fin 11) R
  unfold nativePlainMass
  change (∑ a, ‖(1 : ℂ) * ψ (e a).2‖^2) = _
  rw [Equiv.sum_comp e (fun p => ‖(1 : ℂ) * ψ p.2‖^2),Fintype.sum_prod_type]
  change (∑ _ : Unit, ∑ x : NativeUseBareTime v 10 R, ‖1 * ψ x‖^2) = _
  simp only [one_mul,Fintype.sum_unique]

/-- All strict original target CCZ refinements and compatible shifted
physical rows share the single incoming clear mass, even for states
entangled with the rest of the original computation. -/
theorem targetCCZStrictLoadedSuffix_total_mass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (q : ∀ k, cvqcPrivate13_W v k × cvqcPrivate13_W v k) (ψ : NativeUseBareTime v 0 R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let tape := futureUseMasksEquiv m 0 10 (fun j => q (0+j.val))
    (∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0) (nativeUseBareAccept v π b)
        0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))) ≤ nativePlainMass ψ := by
  dsimp only
  let mask (k : ℕ) := (q k).1
  calc
    _ = ∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
        nativePlainMass (nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ ψ) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      let state := nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ ψ
      have hAt := targetCCZStrictLoadedSuffix_eq_bare v split tracks π b q 0 10 (by decide) y ψ
      exact (congrArg (nativePlainMass (A := TargetCCZPauliRegister v split tracks R 10)) hAt).trans
        (cvqcPrivate13_targetCCZLoadedFromBare_end_mass v split tracks b state)
    _ ≤ _ := nativeUseBareBranchMatrix_total_mass_le v split tracks π mask ψ

private theorem cvqcPrivate13_targetCCZBareAccept_iff (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (k : ℕ) (word : cvqcPrivate13_W v k) :
    word ∈ nativeUseBareAccept v π b k 0 ↔ word ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k) := by
  rw [nativeUseGroupAcceptSet_mem_iff_decode]
  simp only [nativeUseBareAccept,Finset.mem_filter,Finset.mem_univ,true_and]

private noncomputable def cvqcPrivate13_targetCCZBareRefinementEquiv (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (raw : ∀ k, cvqcPrivate13_W v k) :
    (k h : ℕ) → NativeUseBareBranchWords v π b k h ≃
      FutureUseOutcomes (nativeUseLayerGroupWidth v) raw (fun k _ => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k)) k h
  | _,0 => Equiv.refl _
  | k,h+1 => (Equiv.subtypeEquiv (Equiv.refl _) (cvqcPrivate13_targetCCZBareAccept_iff v π b k)).prodCongr
      (cvqcPrivate13_targetCCZBareRefinementEquiv v π b raw (k+1) h)

private theorem cvqcPrivate13_targetCCZBareRefinementEquiv_plain {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (raw : ∀ k, cvqcPrivate13_W v k)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : NativeUseBareBranchWords v π b k h) (ψ : TargetCCZPauliRegister v split tracks R k → ℂ) :
    let V := TargetCCZPauliRegister v split tracks R
    let U := targetCCZPauliClearAt v split tracks π b
    loadedSuffixPlain (nativeUseLayerGroupWidth v) V U (fun _ => 0) (nativeUseBareAccept v π b) k h q y ψ =
      loadedSuffixPlain (nativeUseLayerGroupWidth v) V U raw (fun k _ => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))
        k h q (cvqcPrivate13_targetCCZBareRefinementEquiv v π b raw k h y) ψ := by
  intro V U
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [loadedSuffixPlain,loadedSuffixPlain]
    exact ih (k+1) q.2 y.2 _

/-- The single strict plaintext budget for a CCZ instruction uses the
same compatible outcomes as its actual arbitrary native read path. The
full selector, prover messages and raw replies remain in the separate
outer Pauli operator of that path. -/
theorem targetCCZNativeReadPath_strictMass_le {R : Type*} [Fintype R] [DecidableEq R] {ambient : ℕ}
    (v cap : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (fields : NativePacketPathFields ambient)
    (q : ∀ k, cvqcPrivate13_W v k × cvqcPrivate13_W v k) (ψ : NativeUseBareTime v 0 R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let tape := futureUseMasksEquiv m 0 10 (fun j => q (0+j.val))
    let path (b : UseDecodedRecord) := targetCCZNativeReadPath cap π b fields
    let raw (b : UseDecodedRecord) (k : ℕ) := (path b).select k ((path b).raw k)
    let accept (b : UseDecodedRecord) (k : ℕ) (_ : cvqcPrivate13_W v k) := (path b).accept k
    (∑ b : UseDecodedRecord, ∑ y : FutureUseOutcomes m (raw b) (accept b) 0 10,
      nativePlainMass (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (raw b) (accept b)
        0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))) ≤ nativePlainMass ψ := by
  intro m V tape path raw accept
  refine (le_of_eq ?_).trans (targetCCZStrictLoadedSuffix_total_mass_le v split tracks π q ψ)
  apply Finset.sum_congr rfl
  intro b _
  symm
  let e := cvqcPrivate13_targetCCZBareRefinementEquiv v π b (raw b) 0 10
  apply Fintype.sum_equiv e
  intro y
  exact congrArg (nativePlainMass (A := V 10)) (cvqcPrivate13_targetCCZBareRefinementEquiv_plain v split tracks π b (raw b)
    0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))

end QSampVerif

end



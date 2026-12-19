-- Prove2me | Definitions.hex_29.hex_b6.Def_CVQC_TargetCircuit_bec30cd157
-- name    : CVQC_TargetCircuit_bec30cd157
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:42:10.414906+00:00
-- url     : https://prove2.me/theorems/29b605d4-6f36-583c-b5b8-ec8fd4e9b762
-- title:
--   Target Clear Gate Trap
-- statement:
--   - **Target Clear Gate Trap.** An earliest high-weight packet during the gate schedule annihilates the full original clear branch whenever its inferred fault hits a trap.
--   - **Target Clear Hadamard Charts.** Open the original Hadamard pair with the arbitrary live column and all unchanged future and retired registers.
--   - **Target Clear Terminal Mass.** The clear factor of the physical Pauli history has a compiled sample factor after a compatible low-weight gate prefix. A hit on a checked terminal trap makes the same full row sum zero.
--   - **Target Original Four Columns.** The accepted target chart gives the original Four forest on exactly the same selected packet addresses and terminal key log.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetClearGateTrap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateTrap.lean), [Lem_QSampVerif_ProtocolTargetClearHadamardCharts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearHadamardCharts.lean), [Lem_QSampVerif_ProtocolTargetClearTerminalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearTerminalMass.lean), [Lem_QSampVerif_ProtocolTargetOriginalFourColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalFourColumns.lean), [Lem_QSampVerif_ProtocolTargetChronologicalResidualAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalResidualAverage.lean), [Lem_QSampVerif_ProtocolTargetClearFirstHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFirstHigh.lean), [Lem_QSampVerif_ProtocolTargetClearGateRefinementRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateRefinementRows.lean), [Lem_QSampVerif_ProtocolTargetClearLoadedCCZBranch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearLoadedCCZBranch.lean), [Lem_QSampVerif_ProtocolTargetClearLoadedHadamardBoundary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearLoadedHadamardBoundary.lean), [Lem_QSampVerif_ProtocolTargetClearTerminalFineWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearTerminalFineWords.lean), [Lem_QSampVerif_ProtocolTargetOriginalFourProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalFourProduct.lean), [Lem_QSampVerif_ProtocolTargetChronologicalReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalReference.lean), [Lem_QSampVerif_ProtocolTargetChronologicalResidualMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalResidualMass.lean), [Lem_QSampVerif_ProtocolTargetClearFineHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFineHistory.lean), [Lem_QSampVerif_ProtocolTargetClearGateActualTimeline](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateActualTimeline.lean), [Lem_QSampVerif_ProtocolTargetClearRefinementRecover](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearRefinementRecover.lean), [Lem_QSampVerif_ProtocolTargetNativeFirstHighLabels](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeFirstHighLabels.lean), [Lem_QSampVerif_ProtocolTargetStrictRefinement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetStrictRefinement.lean), [Lem_QSampVerif_ProtocolTargetChronologicalPauliMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalPauliMass.lean), [Lem_QSampVerif_ProtocolTargetClearFineRefinement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFineRefinement.lean), [Lem_QSampVerif_ProtocolTargetClearGateHistoryTimeline](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateHistoryTimeline.lean), [Lem_QSampVerif_ProtocolTargetClearGateMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateMass.lean), [Lem_QSampVerif_ProtocolTargetNativeClearHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeClearHistory.lean), [Lem_QSampVerif_ProtocolTargetOrderReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOrderReference.lean), [Lem_QSampVerif_ProtocolTargetClearFineHistoryTimeline](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFineHistoryTimeline.lean), [Lem_QSampVerif_ProtocolTargetClearLowMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearLowMass.lean), [Lem_QSampVerif_ProtocolTargetHistoryOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHistoryOperator.lean), [Lem_QSampVerif_ProtocolTargetInitialPadRefinement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitialPadRefinement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearGateTrap.lean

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

import Definitions.hex_1f.hex_91.Def_CVQC_TargetCircuit_4fa9a4d45e
import Definitions.hex_a2.hex_ab.Def_CVQC_TargetCircuit_9609d416a2
import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_7a.hex_a4.Def_CVQC_TargetCircuit_98cce2507a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateTrap


set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate1_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate1_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  NativeMeasuredWord (targetReadPadWidth v lam C j)
private abbrev cvqcPrivate1_Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem cvqcPrivate1_targetRoundAvoidsTraps_reindex {v : ℕ} (π : Equiv.Perm (Positions v))
    {r s : Option TargetReadRound} (e : r = s) (label : cvqcPrivate1_Label (targetRoundPadWidth v r)) :
    ¬targetRoundAvoidsTraps v π r label →
      ¬targetRoundAvoidsTraps v π s (Equiv.cast (congrArg (cvqcPrivate1_Label ∘ targetRoundPadWidth v) e) label) := by
  cases e
  exact id

/-- An earliest high-weight packet during the gate schedule annihilates
the full original clear branch whenever its inferred fault hits a trap. -/
theorem targetClearTimeline_firstGateTrapZero {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate1_Last lam C), orders i = b.order i)
    (aux : Fin (cvqcPrivate1_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, cvqcPrivate1_Label (targetReadPadWidth v lam C j)) (y : ∀ j, cvqcPrivate1_Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (first : Fin (targetReadRounds lam C).length) (fault : NativePacketHighRead v)
    (hFirst : targetEarliestHighPacket v lam C (fun j => q j) = some (first,fault))
    (hGateWindow : first.val < targetReadGateStart lam C (cvqcPrivate1_Last lam C))
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    loadedClearTimeline U word ψ₀ (targetReadRounds lam C).length = 0 := by
  intro B selected U word ψ₀
  let flow := loadedClearTimeline U word ψ₀
  refine loadedClearTimeline_zero_after U word ψ₀ first.isLt ?_
  have hEarlier (j : ℕ) (hj : j < first.val) :
      targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j) :=
    targetEarliestHighPacket_before v lam C (fun j => q j) first fault hFirst
      ⟨j,hj.trans first.isLt⟩ hj
  have hHit (j : ℕ) (he : first.val = j) :
      ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[j]?) (q j) :=
    he ▸ targetEarliestHighPacket_trap v lam C (fun j => q j) first fault hFirst π hTrap
  rcases targetReadRound_cases_at lam C first with ⟨i,wire,hGate,hClock,_⟩ | ⟨i,a,d,e,s,hGate,hClock,_⟩ | ⟨out,hClock,_⟩
  · let k := targetReadGateStart lam C i.val
    have hAt : first.val = k := hClock
    have hBefore : k ≤ first.val := hAt.symm ▸ le_rfl
    obtain ⟨ξ,hBoundary⟩ := targetClearTimeline_lowPrefix R hOut π split tracks b output
      orders hOrder aux ξ₀ q y i i.isLt.le
      (fun j hj => hY j ((hj.trans_le hBefore).trans first.isLt))
      (fun j hj => hEarlier j (hAt.symm ▸ hj))
    have hDesc := targetReadRound_hadamard lam C i wire hGate
    let width : targetReadPadWidth v lam C k = 1*(3*7^v+3*7^v) :=
      congrArg (targetRoundPadWidth v) hDesc
    let Y := Equiv.cast (congrArg NativeMeasuredWord width) (y k)
    let Q := Equiv.cast (congrArg cvqcPrivate1_Label width) (q k)
    have hk := (List.getElem?_eq_some_iff.mp hDesc).choose
    have hY₁ := targetRoundNativeAccept_reindex π b output hDesc (y k) (hY k hk)
    change Y ∈ targetRoundNativeAccept π b output (some (.hadamard i.val)) at hY₁
    rw [targetRoundNativeAccept,dif_pos i.isLt] at hY₁
    have hQ₁ := cvqcPrivate1_targetRoundAvoidsTraps_reindex π hDesc (q k) (hHit k hAt)
    change ¬targetRoundAvoidsTraps v π (some (.hadamard i.val)) Q at hQ₁
    have hQ : ¬nativeUseGroupAvoidsTrap v π (.hadamard 0) Q :=
      fun h => hQ₁ ((targetRoundAvoidsTraps_iff_group v π (.hadamard i.val) Q).mpr h)
    have h := (targetClearGateState_hadamardStep R hOut π split tracks b selected orders i wire hGate ξ Q Y hY₁).2 hQ
    change flow (first.val+1) = 0
    rw [hAt]
    change (fun z => (U k *ᵥ flow k) (word k,z)) = 0
    rw [show flow k = targetClearGateState v lam C orders i ξ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le) from hBoundary]
    have hWord : Equiv.cast (congrArg NativeMeasuredWord width.symm) (Y+Q.1) = word k :=
      nativeMeasuredWord_inverse_shift width (y k) (q k)
    rw [← hWord]
    exact h
  · let k := targetReadGateStart lam C i.val
    have hAt : first.val = k+s.val := hClock
    have hBefore : k ≤ first.val := hAt.symm ▸ Nat.le_add_right k s.val
    obtain ⟨ξ,hBoundary⟩ := targetClearTimeline_lowPrefix R hOut π split tracks b output
      orders hOrder aux ξ₀ q y i i.isLt.le
      (fun j hj => hY j ((hj.trans_le hBefore).trans first.isLt))
      (fun j hj => hEarlier j (hj.trans_le hBefore))
    let hDesc (t : Fin 10) := targetReadRound_ccz lam C i a d e t hGate
    let width (t : Fin 10) : targetReadPadWidth v lam C (k+t.val) = (nativeUseLayerGroup t).width v :=
      congrArg (targetRoundPadWidth v) (hDesc t)
    let Y (t : Fin 10) := Equiv.cast (congrArg NativeMeasuredWord (width t)) (y (k+t.val))
    let Q (t : Fin 10) := Equiv.cast (congrArg cvqcPrivate1_Label (width t)) (q (k+t.val))
    have hY₁ (t : Fin 10) : Y t ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup t) := by
      have hk := (List.getElem?_eq_some_iff.mp (hDesc t)).choose
      have h := targetRoundNativeAccept_reindex π b output (hDesc t) (y (k+t.val)) (hY _ hk)
      change Y t ∈ targetRoundNativeAccept π b output (some (.ccz i.val t)) at h
      rwa [targetRoundNativeAccept,dif_pos i.isLt] at h
    have hLow (t : Fin 10) (ht : t < s) : nativeUseGroupLowWeight v (nativeUseLayerGroup t) (Q t) := by
      have ht' : k+t.val < first.val := hAt.symm ▸ Nat.add_lt_add_left ht k
      have h := targetRoundLowWeight_reindex (hDesc t) (q (k+t.val)) (hEarlier _ ht')
      change targetRoundLowWeight v (some (.ccz i.val t)) (Q t) at h
      exact (targetRoundLowWeight_iff_group v (.ccz i.val t) (Q t)).mp h
    have hWord (t : Fin 10) : word (k+t.val) =
        Equiv.cast (congrArg NativeMeasuredWord (width t).symm) (Y t+(Q t).1) :=
      (nativeMeasuredWord_inverse_shift (width t) (y (k+t.val)) (q (k+t.val))).symm
    have hQ₁ := cvqcPrivate1_targetRoundAvoidsTraps_reindex π (hDesc s) (q (k+s.val)) (hHit _ hAt)
    change ¬targetRoundAvoidsTraps v π (some (.ccz i.val s)) (Q s) at hQ₁
    have hQ : ¬nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) (Q s) :=
      fun h => hQ₁ ((targetRoundAvoidsTraps_iff_group v π (.ccz i.val s) (Q s)).mpr h)
    change flow (first.val+1) = 0
    rw [hAt]
    exact (targetClearTimeline_cczStep R hOut π split tracks b orders i a d e hGate (hOrder i)
      (aux i) word ψ₀ ξ Q Y hY₁ hBoundary hWord).2 s hLow hQ
  · exact False.elim (Nat.not_lt_of_ge (hClock.symm ▸ Nat.le_add_right _ out.val) hGateWindow)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearHadamardCharts


set_option autoImplicit false
set_option maxHeartbeats 3050000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Open the original Hadamard pair with the arbitrary live column
and all unchanged future and retired registers. -/
theorem targetClearLoadedHadamard_open {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (cvqcPrivate2_Last lam C)) (wire : Fin (cvqcPrivate2_Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R i) :
    let s := targetGateHadamardInput R i wire hGate x
    targetClearLoadedGate orders i ψ x =
      (targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate2_Last lam C-(i.val+1)) s.2.2.1 * ψ (s.2.1,s.2.2.2)) *
        encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2 := by
  intro s
  let z := targetGateBoundaryOpen R i x
  let H := cast (targetGateFresh_hadamard v i wire hGate) z.2.1
  have h := targetClearLoadedGate_open R orders i ψ x
  change _ = (targetClearGateFresh v lam C orders i z.2.1 *
    targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate2_Last lam C-(i.val+1)) z.2.2.1) * ψ (z.1,z.2.2.2) at h
  rw [targetClearGateFresh_hadamard orders i wire hGate] at h
  change targetClearLoadedGate orders i ψ x =
    (targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate2_Last lam C-(i.val+1)) z.2.2.1 * ψ (z.1,z.2.2.2)) *
      encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ H.1 H.2
  rw [h]
  ac_rfl

/-- The decoded H row closes the original whole-gate chart while
leaving its future-bank amplitude unchanged. -/
theorem targetClearLoadedHadamard_close {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (π : Equiv.Perm (Positions v)) (orders : ℕ → Fin 3 → Bool) (i : Fin (cvqcPrivate2_Last lam C))
    (wire : Fin (cvqcPrivate2_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (b : BellLabel) (w : cvqcPrivate2_HWord v)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R (i.val+1)) :
    let Ref := TargetGateOutside v lam C R i
    let future := targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate2_Last lam C-(i.val+1))
    let input (r : RegisterBasis v (cvqcPrivate2_Width lam C) × Ref) := future r.2.1 * ψ (r.1,r.2.2)
    targetClearLoadedHadamardRow v (cvqcPrivate2_Width lam C) π wire b w input
      ((targetGateHadamardOutput R i wire hGate).symm x) =
      targetClearLoadedGate orders (i.val+1) (targetClearLoadedHadamardGateBranch π i wire hGate b w ψ) x := by
  intro Ref future input
  change targetClearLoadedHadamardRow v (cvqcPrivate2_Width lam C) π wire b w input (x.1,x.2.1,x.2.2.2) =
    future x.2.1 * targetClearLoadedHadamardRow v (cvqcPrivate2_Width lam C) π wire b w ψ (x.1,x.2.2.2)
  exact targetClearLoadedHadamardRow_mulRef (R := TargetGateOutside v lam C R i)
    (S := targetGatePastBasis v lam C R i) v (cvqcPrivate2_Width lam C) π wire b w Prod.snd (future ∘ Prod.fst) ψ
      x.1 (x.2.1,x.2.2.2)

/-- The absolute native H matrix gives the same decoded row on any
physical input amplitude with its untouched original reference. -/
theorem targetChronologicalHadamard_arbitraryRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (selected : Fin (cvqcPrivate2_Last lam C) → Fin 3 → Bool)
    (i : Fin (cvqcPrivate2_Last lam C)) (wire : Fin (cvqcPrivate2_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : RegisterBasis v (cvqcPrivate2_Width lam C) × TargetGateOutside v lam C R i → ℂ) (w : cvqcPrivate2_HWord v) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let beginChart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let endChart : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalHadamardSucc i wire hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let input := beginChart.trans (targetGateHadamardInput R i wire hGate)
    let result := endChart.trans (targetGateHadamardOutput R i wire hGate).symm
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let loaded (s : LoadedHadamardBasis v (cvqcPrivate2_Width lam C) (TargetGateOutside v lam C R i)) :=
      ψ s.2 * encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k
    (fun z => (U *ᵥ (loaded ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      targetClearLoadedHadamardRow v (cvqcPrivate2_Width lam C) π wire (b.hadamard i) w ψ ∘ result := by
  intro k B beginChart endChart input result width loaded U
  let r := TargetChronologicalRead.hadamard i wire hGate
  rw [show U = r.prepare R hOut split tracks selected (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks selected (some (π,b)) r]
  let Ref := TargetGateOutside v lam C R i
  let P := preparePhysicalBellRead v 1 π (loadedHadamardPreparation v (cvqcPrivate2_Width lam C) wire Ref)
  let F := targetClearHadamardFrame v (cvqcPrivate2_Width lam C) wire (b.hadamard i) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let M := ((1 : Matrix (cvqcPrivate2_HWord v) (cvqcPrivate2_HWord v) ℂ) ⊗ₖ Fᴴ) * P
  change (fun z => (targetWindowMatrixMove width input result M *ᵥ (loaded ∘ input))
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) = _
  rw [targetWindowMatrixMove_row]
  have hInput : (loaded ∘ input) ∘ input.symm = loaded := by
    funext x
    exact congrArg loaded (input.apply_symm_apply x)
  rw [hInput]
  have hRow : (fun z => (M *ᵥ loaded) (w,z)) =
      targetClearLoadedHadamardRow v (cvqcPrivate2_Width lam C) π wire (b.hadamard i) w ψ := by
    unfold M
    rw [← Matrix.mulVec_mulVec,nativePacket_row_tensor]
    simp only [F,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    rfl
  exact congrArg (· ∘ result) hRow

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalMass


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate3_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate3_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate3_Last lam C)
private abbrev cvqcPrivate3_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

private theorem cvqcPrivate3_targetTerminal_totalClock (lam : ℕ) (C : TargetCircuit) :
    C.outW.length+cvqcPrivate3_Start lam C = (targetReadRounds lam C).length := by
  rw [targetReadRounds_length_eq,targetTerminalWires_length,Nat.add_comm]

/-- The clear factor of the physical Pauli history has a compiled
sample factor after a compatible low-weight gate prefix. A hit on a
checked terminal trap makes the same full row sum zero. -/
theorem targetChronologicalClearTerminalMass {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate3_Last lam C), orders i = b.order i)
    (aux : Fin (cvqcPrivate3_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, cvqcPrivate3_Word (targetReadPadWidth v lam C) j × cvqcPrivate3_Word (targetReadPadWidth v lam C) j)
    (hGateLow : ∀ j, j < cvqcPrivate3_Start lam C → targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j)) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := cvqcPrivate3_Start lam C
    let h := C.outW.length
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate3_Word m j) := path.accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let Q := futureUseMasksEquiv m 0 k (fun j => q (0+j.val))
    let whole := futureUseMasksEquiv m 0 count (fun j => q (0+j.val))
    let flat := (targetTerminalReadWord v lam C (fun j => (q (k+j.val)).1),
      targetTerminalReadWord v lam C (fun j => (q (k+j.val)).2))
    let noFlip := ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h flat j)
    let gateMass := ∑ y : FutureUseOutcomes m select accept 0 k,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 k Q y ψ₀)
    let mass := ∑ y : FutureUseOutcomes m select accept 0 count,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 count whole y ψ₀)
    ((∀ j : Fin h, targetRoundLowWeight v ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val))) →
      mass = if noFlip then compiledTargetLaw lam C (some (List.ofFn output)) * gateMass else 0) ∧
    (∀ j : Fin h, ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val)) → mass = 0) := by
  intro B m k h count path select accept U ψ₀ Q whole flat noFlip gateMass mass
  let tail := futureUseMasksEquiv m k h (fun j => q (k+j.val))
  let endEq : k = physicalReadPathEnd 0 k := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
  let prefixRow (y : FutureUseOutcomes m select accept 0 k) :=
    loadedSuffixPlain m B U select accept 0 k Q y ψ₀
  let suffixMass (y : FutureUseOutcomes m select accept 0 k) :=
    ∑ z : FutureUseOutcomes m select accept k h,
      nativePlainMass (loadedSuffixPlain m B U select accept k h tail z
        (prefixRow y ∘ Equiv.cast (congrArg B endEq)))
  have hConcat : mass = ∑ y : FutureUseOutcomes m select accept 0 k, suffixMass y := by
    have hJoin := nativePacketPlainConcat_sum m U select accept 0 k h endEq (cvqcPrivate3_targetTerminal_totalClock lam C) Q tail ψ₀
    rw [show nativePacketLabelConcatAt m 0 k h endEq (cvqcPrivate3_targetTerminal_totalClock lam C) (Q,tail) = whole from
      nativePacketLabelConcatAt_table m q 0 k h endEq (cvqcPrivate3_targetTerminal_totalClock lam C)] at hJoin
    exact hJoin
  have hCoeff (y : FutureUseOutcomes m select accept 0 k) :
      ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).card < 3^v) →
        suffixMass y = if noFlip then
          compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass (prefixRow y) else 0) ∧
      (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).map π.symm.toEmbedding ⊆
        MeasurementBasis.z.unchecked → suffixMass y = 0) := by
    obtain ⟨ξ,hInput,hMass⟩ := targetClearPrefix_terminalInput R hOut π split tracks cap b output step msg raw
      orders hOrder aux ξ₀ q hGateLow y
    have hIn : prefixRow y ∘ Equiv.cast (congrArg B endEq) =
        targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
          targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl := hInput
    have hP : nativePlainMass (prefixRow y) = nativePlainMass ξ := hMass
    unfold suffixMass
    rw [hIn,hP]
    have hTerminal := targetChronologicalTerminal_plainMass R hOut π split tracks cap b output step msg raw ξ tail
    have hTail : (futureUseMasksEquiv m k h).symm tail = fun j : Fin h => q (k+j.val) :=
      (futureUseMasksEquiv m k h).symm_apply_apply _
    let table := (futureUseMasksEquiv m k h).symm tail
    let tableFlat := (targetTerminalReadWord v lam C (fun j => (table j).1),
      targetTerminalReadWord v lam C (fun j => (table j).2))
    let terminalMass := ∑ z : FutureUseOutcomes m select accept k h,
      nativePlainMass (loadedSuffixPlain m B U select accept k h tail z
        (targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
          targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl))
    change ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h tableFlat j)).card < 3^v) →
      terminalMass = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h tableFlat j)
        then compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass ξ else 0) ∧
      (∀ j, ¬(MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h tableFlat j)).map π.symm.toEmbedding ⊆
        MeasurementBasis.z.unchecked → terminalMass = 0) at hTerminal
    have hFlat : tableFlat = flat := by
      unfold tableFlat table
      rw [hTail]
    rw [hFlat] at hTerminal
    exact hTerminal
  rw [hConcat]
  constructor
  · intro hLow
    have hTerminalLow (j : Fin h) : (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).card < 3^v :=
      (targetTerminalFaultLabels π (fun t => q (k+t.val)) j).1.mp (hLow j)
    by_cases hv : noFlip
    · rw [if_pos hv]
      calc
        _ = ∑ y : FutureUseOutcomes m select accept 0 k,
          compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass (prefixRow y) :=
          Finset.sum_congr rfl (fun y _ => by rw [(hCoeff y).1 hTerminalLow,if_pos hv])
        _ = _ := (Finset.mul_sum ..).symm
    · rw [if_neg hv]
      exact Finset.sum_eq_zero (fun y _ => by rw [(hCoeff y).1 hTerminalLow,if_neg hv])
  · intro j hTrap
    have h := fun pass => hTrap ((targetTerminalFaultLabels π (fun t => q (k+t.val)) j).2.mpr pass)
    exact Finset.sum_eq_zero (fun y _ => (hCoeff y).2 j h)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourColumns


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement PauliBinary
open scoped Classical Matrix

noncomputable section

/-- The accepted target chart gives the original Four forest on exactly
the same selected packet addresses and terminal key log. -/
theorem TargetAcceptedLayout.fourReplay {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    FourRosterReplay v depth B.bits B.base ambient B.sourceRounds gates reports B.perm
      (protocolPreparationJobs lam C) B.tapes B.keys :=
  ⟨B.tapesLength,B.dataFits,B.keysFit,B.keyDigits,hSlots⟩

def flatRootColumn (kind : PreparationTreeKind) (v depth : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (bank : List (Str × List Str)) (order : Bool)
    (word : Qubits (kind.resourceRows v)) : ℂ :=
  (wordPadMatrix (distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth) *ᵥ
    kind.plainResourceColumn v order π) ((bitsEquiv _).symm word)

private theorem cvqcPrivate4_flatRootColumn_cast {kind k : PreparationTreeKind} (h : kind = k) (v depth : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (bank : List (Str × List Str)) (order : Bool)
    (word : Qubits (kind.resourceRows v)) :
    flatRootColumn kind v depth π bank order word = flatRootColumn k v depth π bank order
      (fun j => word (Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) h.symm) j)) := by
  cases h
  rfl

theorem HNTest.NativeMeasurement.FourRosterReplay.preparedRoot_onBits {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) (kind : PreparationTreeKind)
    (hKind : jobs[j] = kind) (hCCZ : kind ≠ .ccz) (hCNOT : kind ≠ .cnotPair) (x : Qubits ambient) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
    forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn kind v depth π (L.distillationBank keys) (R.originalJobSecret j) (fun row =>
        x (R.originalWirePlacement ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)) := by
  intro L
  unfold forestColumn FourRosterReplay.preparedLeaf
  dsimp only
  rw [dif_neg (fun e => hCNOT (hKind.symm.trans e)),if_neg (fun e => hCCZ (hKind.symm.trans e)),
    if_neg (fun e => hCCZ (hKind.symm.trans e))]
  exact cvqcPrivate4_flatRootColumn_cast hKind v depth π _ _ _

theorem flatRootColumn_vec {kind : PreparationTreeKind} (v : ℕ) (word : Qubits (kind.resourceRows v))
    (i : Fin kind.logicalWires) (p : Positions v) :
    kind.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word)) i p =
      packetBit (word (kind.flattenedResource v (i,p))) := by
  rw [(bitsEquiv (kind.resourceRows v)).apply_symm_apply]
  rfl

private theorem cvqcPrivate4_reportPerm_of_flat {v : ℕ} {π : Equiv.Perm (Positions v)} {flat : Equiv.Perm (Fin (3*7^v))}
    (h : flat = flatTrapPermutation π) : PreparationTreeKind.reportPerm v flat = π := by
  rw [h]
  apply Equiv.ext
  intro p
  simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]

private theorem cvqcPrivate4_preparationLeaf_castBank {kind other : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : kind = other) (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (keys : List Str) :
    ((h ▸ L : PreparationLeafPlacement other v base ambient sourceRounds plans).distillationBank keys) = L.distillationBank keys := by
  cases h
  rfl

/-- The original zero job's surviving physical column is the exact
authenticated logical zero at the corresponding initial target wire. -/
theorem targetOriginalZeroColumn {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (π : Equiv.Perm (Positions v)) (hPerm : B.perm = flatTrapPermutation π)
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) :
    let R := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
    let addr := targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩
    let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
    (∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    ∀ x : Qubits ambient, forestColumn R.originalWirePlacement R.preparedLeaf ⟨addr.1,addr.2.1⟩ x =
      cipherBasis v π (pads q) false ((ambientPacketBasis place x).1 q) := by
  intro R jobs plans addr place hZero x
  obtain ⟨L,hRecord,hPad⟩ := hZero
  let j := addr.1
  let l := addr.2.1
  have hKind : jobs[j] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
  let raw := preparationRosterLeafPlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
    B.tapesLength B.dataFits B.keysFit j
  have hBank : raw.distillationBank B.keys = L.distillationBank B.keys := by
    have hRaw := preparationRosterLeafPlacement_at v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
      B.tapesLength B.dataFits B.keysFit j
    change B.roster[q.val]? = some (tup (preparationSelectedRunBank jobs[j] v B.base raw.first
      (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys raw.selected)) at hRaw
    rw [← raw.distillationBank_encode B.keys,hRecord] at hRaw
    exact targetDistillationKeyRecords_injective (Option.some.inj hRaw.symm)
  let word (row : Fin (PreparationTreeKind.zero.resourceRows v)) : Bool :=
    x (B.place ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)
  have hCol : forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn .zero v depth B.perm (L.distillationBank B.keys) (R.originalJobSecret j) word := by
    rw [← hBank]
    exact FourRosterReplay.preparedRoot_onBits R j l .zero hKind (by decide) (by decide) x
  have hBasis :
      (PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word))) ⟨0,by decide⟩ =
        (ambientPacketBasis place x).1 q := by
    funext p
    rw [flatRootColumn_vec,ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change B.place _ = B.place _
    apply B.place.injective.eq_iff.mpr
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        change (finProdFinEquiv p).val+(3*7^v)*0 = (finProdFinEquiv p).val
        simp
  rw [hCol]
  unfold flatRootColumn
  rw [PreparationTreeKind.wordPad_plainResourceColumn_zero,PreparationTreeKind.binaryResourcePads_replayed]
  erw [hBasis,cvqcPrivate4_reportPerm_of_flat hPerm,← hPad]

/-- The original H job's surviving physical column is the exact
authenticated two-packet column used at its compiled instruction. -/
theorem targetOriginalHadamardColumn {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (π : Equiv.Perm (Positions v)) (hPerm : B.perm = flatTrapPermutation π)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (pads : RegisterKeys v 2) :
    let R := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
    let addr := targetHadamardResourceAddress v depth lam C i q hGate (0,⟨0,by positivity⟩)
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
      B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
      ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth r) →
    ∀ x : Qubits ambient, forestColumn R.originalWirePlacement R.preparedLeaf ⟨addr.1,addr.2.1⟩ x =
      encryptedHadamardResource v π (pads 0) (pads 1) ((ambientPacketBasis place x).1 0) ((ambientPacketBasis place x).1 1) := by
  intro R jobs plans addr place hPads x
  let j := addr.1
  let l := addr.2.1
  have hKind : jobs[j] = .hadamard :=
    (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i q hGate)).choose_spec
  let raw := preparationRosterLeafPlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
    B.tapesLength B.dataFits B.keysFit j
  let L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans := hKind ▸ raw
  have hBank : L.distillationBank B.keys = raw.distillationBank B.keys := cvqcPrivate4_preparationLeaf_castBank hKind raw B.keys
  have hRecord : B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) := by
    have hRaw := preparationRosterLeafPlacement_at v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
      B.tapesLength B.dataFits B.keysFit j
    change B.roster[targetInstructionRosterBase lam C i.val]? = some (tup (preparationSelectedRunBank jobs[j] v B.base raw.first
      (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys raw.selected)) at hRaw
    rwa [← raw.distillationBank_encode B.keys,← hBank] at hRaw
  let word (row : Fin (PreparationTreeKind.hadamard.resourceRows v)) : Bool :=
    x (B.place ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)
  have hCol : forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn .hadamard v depth B.perm (L.distillationBank B.keys) (R.originalJobSecret j) word := by
    rw [hBank]
    exact FourRosterReplay.preparedRoot_onBits R j l .hadamard hKind (by decide) (by decide) x
  have hBasis :
      (PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word))) =
        (ambientPacketBasis place x).1 := by
    funext r p
    rw [flatRootColumn_vec]
    erw [ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change B.place _ = B.place _
    apply B.place.injective.eq_iff.mpr
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        rfl
  rw [hCol]
  unfold flatRootColumn
  rw [PreparationTreeKind.wordPad_plainResourceColumn_hadamard,PreparationTreeKind.binaryResourcePads_replayed]
  erw [hBasis,cvqcPrivate4_reportPerm_of_flat hPerm,← hPads L hRecord 0,← hPads L hRecord 1]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalResidualAverage


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate5_End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

/-- Average every independent original pad remaining after the output
read. This leaves the joint work and retired bank fully mixed and
preserves exactly the outside marginal of the compatible clear row. -/
theorem targetChronologicalResidual_average {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R] [DecidableEq R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (ρ : Matrix (targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate5_End lam C))
      (targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate5_End lam C)) ℂ) :
    let A := (TargetResidualPacketIndex lam C hOut → Report v) × R
    let E : targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate5_End lam C) ≃ A :=
      targetChronologicalResidualBankBasis v lam C R hOut split tracks
    let ρ' : Matrix A A ℂ := ρ.submatrix E.symm E.symm
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (cvqcPrivate5_End lam C)
        P * ρ * Pᴴ) =
      (liveReference (TargetResidualPacketIndex lam C hOut → Report v)
        (@traceExtracted (TargetResidualPacketIndex lam C hOut → Report v) R _ ρ')).submatrix E E := by
  intro A E ρ'
  let key := targetChronologicalResidualBankKeys v lam C hOut
  let P (p : TargetResidualPacketIndex lam C hOut → Pad (Positions v)) :=
    packetBankPadMatrix π p ⊗ₖ (1 : Matrix R R ℂ)
  have hPad (s : OriginalTargetResidualPads v lam C hOut) :
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (cvqcPrivate5_End lam C) =
      (P (key s)).submatrix E E :=
    targetChronologicalResidualPad_packetBank hOut π split tracks (1 : Matrix R R ℂ) s
  let B := targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate5_End lam C)
  have hSum : (∑ s : OriginalTargetResidualPads v lam C hOut,
      let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (cvqcPrivate5_End lam C)
      P * ρ * Pᴴ) = ∑ s, (P (key s)).submatrix E E * ρ * ((P (key s)).submatrix E E)ᴴ := by
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun M : Matrix B B ℂ => M * ρ * Mᴴ) (hPad s)
  rw [hSum]
  exact @packetBankPadMatrix_indexed_average_on B (TargetResidualPacketIndex lam C hOut) R
    (OriginalTargetResidualPads v lam C hOut) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    v π E key ρ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFirstHigh


set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate6_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate6_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate6_Last lam C)
private abbrev cvqcPrivate6_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- The strict clear factor of the complete original target history
vanishes if its earliest high-weight packet flips a checked trap. The
argument covers the same gate and terminal rows as the physical twirl. -/
theorem targetChronologicalClearMass_firstHighTrap {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate6_Last lam C), orders i = b.order i)
    (aux : Fin (cvqcPrivate6_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, cvqcPrivate6_Word (targetReadPadWidth v lam C) j × cvqcPrivate6_Word (targetReadPadWidth v lam C) j)
    (first : Fin (targetReadRounds lam C).length) (fault : NativePacketHighRead v)
    (hFirst : targetEarliestHighPacket v lam C (fun j => q j) = some (first,fault))
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate6_Word m j) := path.accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let tape := futureUseMasksEquiv m 0 count (fun j => q (0+j.val))
    (∑ y : FutureUseOutcomes m select accept 0 count,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 count tape y ψ₀)) = 0 := by
  intro B m count path select accept U ψ₀ tape
  let k := cvqcPrivate6_Start lam C
  by_cases hg : first.val < k
  · apply Finset.sum_eq_zero
    intro y _
    obtain ⟨Y,hY,hRow⟩ := loadedSuffixPlain_absoluteWords m U select accept count q y ψ₀
    have hZero := targetClearTimeline_firstGateTrapZero R hOut π split tracks b output orders hOrder aux ξ₀
      q Y hY first fault hFirst hg hTrap
    change loadedClearTimeline U (fun j => Y j+(q j).1) ψ₀ count = 0 at hZero
    rw [hRow,show physicalReadPathEnd 0 count = count by rw [physicalReadPathEnd_eq_add,Nat.zero_add],hZero]
    simp [nativePlainMass]
  · have hk : k ≤ first.val := Nat.le_of_not_gt hg
    have hc : count = k+C.outW.length := by
      change (targetReadRounds lam C).length = _
      rw [targetReadRounds_length_eq,targetTerminalWires_length]
    have hIndex : first.val-k < C.outW.length := by
      have hLast : first.val < count := first.isLt
      omega
    let j : Fin C.outW.length := ⟨first.val-k,hIndex⟩
    have hAt : k+j.val = first.val := Nat.add_sub_of_le hk
    have hLow (a : ℕ) (ha : a < k) : targetRoundLowWeight v ((targetReadRounds lam C)[a]?) (q a) :=
      targetEarliestHighPacket_before v lam C (fun z => q z) first fault hFirst
        ⟨a,(ha.trans_le hk).trans first.isLt⟩ (ha.trans_le hk)
    have hHit : ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val)) :=
      hAt.symm ▸ targetEarliestHighPacket_trap v lam C (fun a => q a) first fault hFirst π hTrap
    exact (targetChronologicalClearTerminalMass R hOut π split tracks cap b output step msg raw
      orders hOrder aux ξ₀ q hLow).2 j hHit

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateRefinementRows


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate7_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate7_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate7_W (v s : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v s)

private theorem cvqcPrivate7_targetCCZ_accept_cast {v : ℕ} (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    {k j : ℕ} (e : k = j) (w : cvqcPrivate7_W v k) :
    w ∈ nativeUseBareAccept v π b k 0 →
      Equiv.cast (congrArg (cvqcPrivate7_W v) e) w ∈ nativeUseBareAccept v π b j 0 := by
  cases e
  exact id

private theorem cvqcPrivate7_targetCCZ_bareAccept_iff (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (k : ℕ) (w : cvqcPrivate7_W v k) :
    w ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k) ↔ w ∈ nativeUseBareAccept v π b k 0 := by
  rw [nativeUseGroupAcceptSet_mem_iff_decode]
  simp only [nativeUseBareAccept,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem cvqcPrivate7_targetCCZ_width_cast_back {v : ℕ} (Y : ∀ (j : ℕ), cvqcPrivate7_W v j)
    {a b : ℕ} (he : a = b) : Equiv.cast (congrArg (cvqcPrivate7_W v) he) (Y a) = Y b := by
  cases he
  rfl

/-- Recover the original strict H row on its exact physical packet width. -/
noncomputable def targetStrictHadamardGateRow {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (cvqcPrivate7_Last lam C)) (wire : Fin (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    ↥(strictBellWords v 1 π (fun _ => b.hadamard i)) := by
  let k := targetReadGateStart lam C i.val
  let desc := targetReadRound_hadamard lam C i wire hGate
  let Y := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) desc) (y k)
  have h := targetRoundNativeAccept_reindex π b output desc (y k)
    (hY k (List.getElem?_eq_some_iff.mp desc).choose)
  change Y ∈ targetRoundNativeAccept π b output (some (.hadamard i.val)) at h
  rw [targetRoundNativeAccept,dif_pos i.isLt] at h
  exact ⟨Y,h⟩

/-- Recover each strict CCZ row from its absolute native word without
changing the original stage index or the complete decoded record. -/
noncomputable def targetStrictCCZGateWord {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (cvqcPrivate7_Last lam C)) (a d e : Fin (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (s : Fin 10) : ↥(nativeUseBareAccept v π (b.ccz i) s 0) := by
  let k := targetReadGateStart lam C i.val+s.val
  let desc := targetReadRound_ccz lam C i a d e s hGate
  let Y := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) desc) (y k)
  have h := targetRoundNativeAccept_reindex π b output desc (y k)
    (hY k (List.getElem?_eq_some_iff.mp desc).choose)
  change Y ∈ targetRoundNativeAccept π b output (some (.ccz i.val s)) at h
  rw [targetRoundNativeAccept,dif_pos i.isLt] at h
  exact ⟨Y,(cvqcPrivate7_targetCCZ_bareAccept_iff v π (b.ccz i) s Y).mp h⟩

/-- Gather the actual ten compatible absolute words into one strict
original CCZ outcome tape. -/
noncomputable def targetStrictCCZGateRows {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (cvqcPrivate7_Last lam C)) (a d e : Fin (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    NativeUseBareBranchWords v π (b.ccz i) 0 10 :=
  (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10)
    (fun s =>
      let word := targetStrictCCZGateWord π b output i a d e hGate y hY s
      let e := (Nat.zero_add s.val).symm
      ⟨Equiv.cast (congrArg (cvqcPrivate7_W v) e) word.val,
        cvqcPrivate7_targetCCZ_accept_cast π (b.ccz i) e word.val word.property⟩)

theorem targetStrictCCZGateRows_table {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (cvqcPrivate7_Last lam C)) (a d e : Fin (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (s : Fin 10) :
    let E := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10
    let T := E.symm (targetStrictCCZGateRows π b output i a d e hGate y hY)
    nativePacketAbsoluteWords (fun j : Fin 10 => (T j).val) s.val =
      (targetStrictCCZGateWord π b output i a d e hGate y hY s).val := by
  intro E T
  let A : ∀ j : Fin 10, ↥(nativeUseBareAccept v π (b.ccz i) (0+j.val) 0) := fun j =>
    let w := targetStrictCCZGateWord π b output i a d e hGate y hY j
    let e := (Nat.zero_add j.val).symm
    ⟨Equiv.cast (congrArg (cvqcPrivate7_W v) e) w.val,cvqcPrivate7_targetCCZ_accept_cast π (b.ccz i) e w.val w.property⟩
  have h : T = A := E.symm_apply_apply A
  rw [h]
  let Y := nativePacketAbsoluteWords (fun j : Fin 10 => (A j).val)
  have hApply : Y (0+s.val) = (A s).val := nativePacketAbsoluteWords_fin _ s
  have hMove : Equiv.cast (congrArg (cvqcPrivate7_W v) (Nat.zero_add s.val)) (Y (0+s.val)) = Y s.val :=
    cvqcPrivate7_targetCCZ_width_cast_back Y (Nat.zero_add s.val)
  rw [hApply] at hMove
  refine hMove.symm.trans ?_
  let word := (targetStrictCCZGateWord π b output i a d e hGate y hY s).val
  change Equiv.cast (congrArg (cvqcPrivate7_W v) (Nat.zero_add s.val))
    (Equiv.cast (congrArg (cvqcPrivate7_W v) (Nat.zero_add s.val).symm) word) = word
  have cancel {a c : ℕ} (he : a = c) (w : cvqcPrivate7_W v c) :
      Equiv.cast (congrArg (cvqcPrivate7_W v) he) (Equiv.cast (congrArg (cvqcPrivate7_W v) he.symm) w) = w := by
    cases he
    rfl
  exact cancel (Nat.zero_add s.val) word

/-- Record the exact strict gate fibre present in the original absolute
clear history. Its H or CCZ record is the same one used by the original
per-cut acceptance predicate. -/
noncomputable def targetClearActualGateRow {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (cvqcPrivate7_Last lam C)) (g : RealInstr (cvqcPrivate7_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    TargetStrictGateRead v π g := by
  cases g with
  | h wire =>
    exact ⟨b.hadamard i,targetStrictHadamardGateRow π b output i wire hGate y hY⟩
  | ccz a d e =>
    exact ⟨b.ccz i,targetStrictCCZGateRows π b output i a d e hGate y hY⟩

/-- The same original refinement as an absolute table on the compiled
gate clock, compatible with the reduced strict history type. -/
noncomputable def targetClearActualGateReadAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (j : ℕ) : targetClearGateReadAt v lam C π j :=
  if h : j < cvqcPrivate7_Last lam C then
    let i : Fin (cvqcPrivate7_Last lam C) := ⟨j,h⟩
    (Equiv.cast (targetClearGateReadAt_eq v lam C π i).symm)
      (targetClearActualGateRow π b output i (compiledTargetWord lam C)[i] rfl y hY)
  else Equiv.cast (show targetClearGateReadAt v lam C π j = Unit from dif_neg h).symm ()

theorem targetClearActualGateReadAt_valid {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (i : Fin (cvqcPrivate7_Last lam C)) :
    (Equiv.cast (targetClearGateReadAt_eq v lam C π i)) (targetClearActualGateReadAt π b output y hY i.val) =
      targetClearActualGateRow π b output i (compiledTargetWord lam C)[i] rfl y hY := by
  unfold targetClearActualGateReadAt
  rw [dif_pos i.isLt]
  let e := Equiv.cast (targetClearGateReadAt_eq v lam C π i)
  change e (e.symm _) = _
  exact e.apply_symm_apply _

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZBranch


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate8_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate8_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate8_W (v j : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v j)

/-- For every strict CCZ refinement the reduced gate branch is exactly
the original ten-read carried clear trajectory. The incoming live
state need not have followed a low-weight trajectory. -/
theorem targetClearLoadedGate_cczBranch {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool) (b : TargetPadRefinement lam C)
    (i : Fin (cvqcPrivate8_Last lam C)) (a d e : Fin (cvqcPrivate8_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (hOrder : orders i = b.order i) (mask : ∀ j, cvqcPrivate8_W v j)
    (y : NativeUseBareBranchWords v π (b.ccz i) 0 10) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let k := targetReadGateStart lam C i.val
    let start := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let close : B (k+10) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalCCZSucc i a d e hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let table := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10).symm y
    let Y := nativePacketAbsoluteWords (fun j : Fin 10 => (table j).val)
    targetChronologicalCCZClearTrajectory R hOut split tracks (targetRefinedCCZMember b) i a d e hGate π b
      (fun j => (mask j,0)) (fun j => Y j) (targetClearLoadedGate orders i ψ ∘ start) 10 =
      targetClearLoadedGate orders (i.val+1)
        (targetClearLoadedCCZGateBranch π split tracks i a d e hGate mask (b.ccz i) y ψ) ∘ close := by
  intro B k start close table Y
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let Ref := TargetCCZGateOutside v lam C R i op
  let : Fintype Ref := targetCCZGateOutsideFintype v R i op
  let selected := targetRefinedCCZMember b
  let chosen := useDecodedBit (b.ccz i).2.2
  let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
  let project (r : Ref) : TargetGateCCZCoreReference v lam C R i op := (r.2.1,r.2.2.2)
  let other := targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen
  let future := targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate8_Last lam C-(i.val+1))
  let refAmp (r : Ref) := other r.1 * future r.2.2.1
  let core := targetClearLoadedCCZBare i op ψ
  let lifted (x : NativeUseBareRegister v 0 Ref) := refAmp x.2.2 * core (nativeUseBareMapRef v 0 project x)
  have hSelected : selected i = orderedNativeUseMembers chosen (orders i) := by
    rw [hOrder]
    rfl
  have hInput : targetClearLoadedGate orders i ψ ∘ start =
      nativeUseFutureTensor v split tracks (b.ccz i) 0 lifted ∘ E 0 := by
    funext z
    have hE := targetCCZChronologicalClearBasis_zero R hOut split tracks selected i a d e hGate z
    change E 0 z = targetGateCCZInput R i a d e hGate op split tracks (selected i) (start z) at hE
    change targetClearLoadedGate orders i ψ (start z) =
      nativeUseFutureTensor v split tracks (b.ccz i) 0 lifted (E 0 z)
    rw [hE,hSelected]
    exact targetClearLoadedGate_cczInput R split tracks orders i a d e hGate (b.ccz i) ψ (start z)
  rw [hInput]
  have hFlow := targetChronologicalCCZClearTrajectory_future R hOut π split tracks selected i a d e hGate b
    (fun j => (mask j,0)) (fun j => Y j) lifted 10
  let word (j : Fin 10) := Y j+mask j
  change _ = nativeUseFutureTensor v split tracks (b.ccz i) 10
    (targetCCZBareTrajectory v split tracks π (b.ccz i) word lifted 10) ∘ E 10 at hFlow
  rw [hFlow]
  have hRef :
      targetCCZBareTrajectory v split tracks π (b.ccz i) word lifted 10 =
        fun x => refAmp x.2.2 * targetCCZBareTrajectory v split tracks π (b.ccz i) word core 10
          (nativeUseBareMapRef v 10 project x) :=
    targetCCZBareTrajectory_mulRef v split tracks π (b.ccz i) word project refAmp core 10
  have hBranch : targetCCZBareTrajectory v split tracks π (b.ccz i) word core 10 =
      nativeUseBareBranchMatrix v split tracks π (b.ccz i) mask 0 10 (by decide) y *ᵥ core :=
    targetCCZBareTrajectory_branchMatrix v split tracks π (b.ccz i) mask y core
  rw [hRef,hBranch]
  funext z
  let row := nativeUseBareBranchMatrix v split tracks π (b.ccz i) mask 0 10 (by decide) y *ᵥ core
  let pass := targetClearLoadedGate orders (i.val+1) (targetClearLoadedCCZReturn i a d e hGate chosen row)
  have hOutRow := targetClearLoadedGate_cczOutput R split tracks orders i a d e hGate (b.ccz i) row (E 10 z)
  change _ = pass (close z)
  refine hOutRow.trans ?_
  exact congrArg pass (targetCCZChronologicalClearBasis_ten R hOut split tracks selected i a d e hGate z)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedHadamardBoundary


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate9_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate9_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate9_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The original H read sends the arbitrary carried live state to the
next gate and keeps the original unopened bank as a tensor factor. -/
theorem targetClearLoadedGate_hadamardRow {v lam : ℕ} {C : TargetCircuit} (R : Type)
    [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (selected : Fin (cvqcPrivate9_Last lam C) → Fin 3 → Bool) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (cvqcPrivate9_Last lam C)) (wire : Fin (cvqcPrivate9_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (w : cvqcPrivate9_HWord v) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let k := targetReadGateStart lam C i.val
    let beginChart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let endChart : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalHadamardSucc i wire hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k
    let carried := targetClearLoadedHadamardGateBranch π i wire hGate (b.hadamard i) w ψ
    (fun z => (U *ᵥ (targetClearLoadedGate orders i ψ ∘ beginChart))
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      targetClearLoadedGate orders (i.val+1) carried ∘ endChart := by
  intro B k beginChart endChart width U carried
  let input := beginChart.trans (targetGateHadamardInput R i wire hGate)
  let output := endChart.trans (targetGateHadamardOutput R i wire hGate).symm
  let Ref := TargetGateOutside v lam C R i
  let future := targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate9_Last lam C-(i.val+1))
  let ψFull (x : RegisterBasis v (cvqcPrivate9_Width lam C) × Ref) := future x.2.1 * ψ (x.1,x.2.2)
  let φ (s : LoadedHadamardBasis v (cvqcPrivate9_Width lam C) Ref) :=
    ψFull s.2 * encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
  have hInput : targetClearLoadedGate orders i ψ ∘ beginChart = φ ∘ input :=
    funext fun x => targetClearLoadedHadamard_open R orders i wire hGate ψ (beginChart x)
  rw [hInput]
  have hRow := targetChronologicalHadamard_arbitraryRow R hOut π split tracks b selected i wire hGate ψFull w
  refine hRow.trans ?_
  funext x
  exact targetClearLoadedHadamard_close R π orders i wire hGate (b.hadamard i) w ψ (endChart x)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalFineWords


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate10_Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev cvqcPrivate10_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- All fine words read at the actual terminal clock, retaining the
per-packet coordinates imposed by the original schedule. -/
abbrev TargetTerminalFineWords (v lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin C.outW.length, cvqcPrivate10_Word v lam C (cvqcPrivate10_Start lam C+j.val)

private noncomputable def cvqcPrivate10_targetChronologicalTerminalFineBasis {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : TargetTerminalFineWords v lam C) :
    (TargetTerminalFineWords v lam C × targetChronologicalBasis v lam C R hOut split tracks
      (physicalReadPathEnd (cvqcPrivate10_Start lam C) C.outW.length)) ≃
      targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate10_Start lam C) :=
  let T := terminalReadWordsEquiv (cvqcPrivate10_Word v lam C) (cvqcPrivate10_Start lam C) C.outW.length
  let D := targetChronologicalTerminalReadChart (lam := lam) R hOut π split tracks
  (((Equiv.addRight mask).trans T).prodCongr (Equiv.refl _)).trans
    (terminalReadBasis (cvqcPrivate10_Start lam C) C.outW.length D).symm

/-- Evaluate one complete fine original terminal row at the fixed
physical shift, with the coherent unmeasured register still present. -/
noncomputable def targetChronologicalTerminalFineRow {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask raw : TargetTerminalFineWords v lam C)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate10_Start lam C) → ℂ)
    (r : targetChronologicalBasis v lam C R hOut split tracks (physicalReadPathEnd (cvqcPrivate10_Start lam C) C.outW.length)) : ℂ :=
  ψ (cvqcPrivate10_targetChronologicalTerminalFineBasis R hOut π split tracks mask (raw,r))

/-- Summing all fine terminal rows at a fixed physical shift is
exactly the original terminal input mass. -/
theorem targetChronologicalTerminalFineRow_sum {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : TargetTerminalFineWords v lam C)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate10_Start lam C) → ℂ) :
    (∑ raw : TargetTerminalFineWords v lam C,
      nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks mask raw ψ)) = nativePlainMass ψ := by
  let L := targetChronologicalBasis v lam C R hOut split tracks
    (physicalReadPathEnd (cvqcPrivate10_Start lam C) C.outW.length)
  let : Fintype L := inferInstanceAs (Fintype (targetChronologicalBasis v lam C R hOut split tracks
    (physicalReadPathEnd (cvqcPrivate10_Start lam C) C.outW.length)))
  let E := cvqcPrivate10_targetChronologicalTerminalFineBasis R hOut π split tracks mask
  exact (Fintype.sum_prod_type (fun x : TargetTerminalFineWords v lam C × L => ‖ψ (E x)‖^2)).symm.trans
    (E.sum_comp (fun x => ‖ψ x‖^2))

/-- The absolute clear chronology agrees with its original fine
terminal row, including the exact absolute packet shifts. -/
theorem targetClearTimeline_terminalFineRow {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C)
    (q : ∀ j, cvqcPrivate10_Word v lam C j × cvqcPrivate10_Word v lam C j) (y : ∀ j, cvqcPrivate10_Word v lam C j)
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let k := cvqcPrivate10_Start lam C
    let h := C.outW.length
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    flow (physicalReadPathEnd k h) = targetChronologicalTerminalFineRow R hOut π split tracks
      (fun j => (q (k+j.val)).1) (fun j => y (k+j.val)) (flow k) := by
  intro k h U word flow
  let B := targetChronologicalBasis v lam C R hOut split tracks
  let m := targetReadPadWidth v lam C
  let A (j : ℕ) (_ : cvqcPrivate10_Word v lam C j) : Finset (cvqcPrivate10_Word v lam C j) := Finset.univ
  let select (j : ℕ) : cvqcPrivate10_Word v lam C j := 0
  let saved (j : Fin h) : ↥(A (k+j.val) (select (k+j.val))) := ⟨y (k+j.val),Finset.mem_univ _⟩
  let Y := terminalReadOutcomesEquiv select A k h saved
  let tape := futureUseMasksEquiv m k h (fun j => q (k+j.val))
  let D := targetChronologicalTerminalReadChart (lam := lam) R hOut π split tracks
  have hTape : terminalReadShifted select A k h tape Y =
      terminalReadWordsEquiv (cvqcPrivate10_Word v lam C) k h (fun j => word (k+j.val)) :=
    terminalReadShifted_table select A k h (fun j => q (k+j.val)) saved
  have hU (j : ℕ) (ha : k ≤ j) (hb : j < k+h) (x : B j → ℂ) : U j *ᵥ x = x ∘ (D j ha hb).symm :=
    targetChronologicalTerminalPrepare_apply R hOut π split tracks (targetRefinedCCZMember b) b j ha hb x
  have hClear := loadedSuffixPlain_terminalReadBasis U select A k h D hU tape Y (flow k)
  have hReplay := loadedClearTimeline_suffix U select A word χ k h tape Y hTape
  change _ = flow (physicalReadPathEnd k h) at hReplay
  rw [← hReplay,hClear,hTape]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourProduct


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement PauliBinary
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

noncomputable section

/-- A compiled instruction with a false public type tag uses one
original H job. Its operand fixes the original two-packet chart. -/
abbrev TargetHadamardIndex (lam : ℕ) (C : TargetCircuit) :=
  {i : Fin (compiledTargetWord lam C).length // PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}

theorem targetHadamardIndex_exists {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    ∃ q : Fin (ambientWidth C.n (targetTicketBits lam C)), (compiledTargetWord lam C)[i.val] = .h q := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact ⟨q,rfl⟩
  | ccz a b c =>
    have hi := i.2
    rw [h] at hi
    exact Bool.noConfusion hi

def targetHadamardOperand {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    Fin (ambientWidth C.n (targetTicketBits lam C)) := (targetHadamardIndex_exists i).choose

theorem targetHadamardOperand_gate {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    (compiledTargetWord lam C)[i.val] = .h (targetHadamardOperand i) :=
  (targetHadamardIndex_exists i).choose_spec

/-- Embed the original initialization and target H jobs into the
selected Four forest. CCZ auxiliary H-like jobs keep their own distinct
positions in the original forest. -/
def targetOriginalFourRoots (v depth lam : ℕ) (C : TargetCircuit) :
    Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C ↪
      (Σ j : Fin (protocolPreparationJobs lam C).length, Fin ((protocolPreparationJobs lam C)[j].realCopies depth)) := by
  let address (s : Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C) :
      PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
    match s with
    | .inl q => targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩
    | .inr i => targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
      (targetHadamardOperand_gate i) (0,⟨0,by positivity⟩)
  let root (s) := (⟨(address s).1,(address s).2.1⟩ :
    Σ j : Fin (protocolPreparationJobs lam C).length, Fin ((protocolPreparationJobs lam C)[j].realCopies depth))
  have hH (i : TargetHadamardIndex lam C) :
      targetInstructionRosterBase lam C (i.val.val+1) = targetInstructionRosterBase lam C i.val.val+1 := by
    rw [targetInstructionRosterBase_succ lam C i.val,targetHadamardOperand_gate i,PhysicalEmitter.gateTag]
    rfl
  have hMin (i : TargetHadamardIndex lam C) :
      ambientWidth C.n (targetTicketBits lam C) ≤ targetInstructionRosterBase lam C i.val.val :=
    targetInstructionRosterBase_mono lam C (Nat.zero_le _)
  have hLt (i j : TargetHadamardIndex lam C) (h : i.val.val < j.val.val) :
      targetInstructionRosterBase lam C i.val.val < targetInstructionRosterBase lam C j.val.val := by
    apply Nat.lt_of_succ_le
    change targetInstructionRosterBase lam C i.val.val+1 ≤ targetInstructionRosterBase lam C j.val.val
    rw [← hH i]
    exact targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
  refine ⟨root,?_⟩
  rintro (q | i) (r | j) he
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun a => a.1.val) he))
  · have he' : q.val = targetInstructionRosterBase lam C j.val.val := congrArg (fun a => a.1.val) he
    exact (Nat.not_le_of_lt q.isLt (he' ▸ hMin j)).elim
  · have he' : targetInstructionRosterBase lam C i.val.val = r.val := congrArg (fun a => a.1.val) he
    exact (Nat.not_le_of_lt r.isLt (he' ▸ hMin i)).elim
  · have he' : targetInstructionRosterBase lam C i.val.val = targetInstructionRosterBase lam C j.val.val :=
      congrArg (fun a => a.1.val) he
    rcases lt_trichotomy i.val.val j.val.val with h | h | h
    · exact (Nat.ne_of_lt (hLt i j h) he').elim
    · exact congrArg Sum.inr (Subtype.ext (Fin.ext h))
    · exact (Nat.ne_of_lt (hLt j i h) he'.symm).elim

theorem targetOriginalFourRoots_prepared (v depth lam : ℕ) (C : TargetCircuit)
    (s : Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C) :
    FourRosterReplay.isPreparedLeaf (targetOriginalFourRoots v depth lam C s) := by
  rcases s with q | i
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- These selected Four columns occupy exactly the initial live zero
packets and the two-packet resources for the target H instructions. -/
theorem targetOriginalFourWires {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let roots := targetOriginalFourRoots v depth lam C
    let initial := (targetInitialLiveGeometry v depth lam C).place.trans global
    forestSelectedWires global (fun a => a ∈ Set.range roots) =
      Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C,
        w ∈ Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
          (targetHadamardOperand_gate i)).trans global)} := by
  intro roots initial
  let jobs := protocolPreparationJobs lam C
  let Root := Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)
  let wires := Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C,
    w ∈ Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
      (targetHadamardOperand_gate i)).trans global)}
  have hRoot (s) : ∀ row : Fin (jobs[(roots s).1].resourceRows v),
      global ⟨(roots s).1,(roots s).2,row⟩ ∈ wires := by
    rcases s with q | i
    · let a := roots (.inl q)
      intro row
      have hKind : jobs[a.1] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
      let p : Fin (3*7^v) := Fin.cast ((congrArg (fun k : PreparationTreeKind => k.resourceRows v) hKind).trans (by simp [PreparationTreeKind.resourceRows,PreparationTreeKind.logicalWires])) row
      apply Or.inl
      refine ⟨(q,p),congrArg global ?_⟩
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Prod.ext rfl (Fin.ext rfl))
    · let a := roots (.inr i)
      intro row
      let H := targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)
      have hKind : jobs[a.1] = .hadamard :=
        (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i))).choose_spec
      let f : Fin (2*(3*7^v)) := Fin.cast (congrArg (fun k : PreparationTreeKind => k.resourceRows v) hKind) row
      let p : Fin 2 × Fin (3*7^v) := finProdFinEquiv.symm f
      apply Or.inr
      refine ⟨i,p,congrArg global ?_⟩
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change (finProdFinEquiv p).val = f.val
          exact congrArg (fun y : Fin (2*(3*7^v)) => y.val) (finProdFinEquiv.apply_symm_apply f)
  ext w
  constructor
  · rintro ⟨⟨j,l,row⟩,⟨s,hs⟩,rfl⟩
    let good (a : Root) := ∀ row : Fin (jobs[a.1].resourceRows v), global ⟨a.1,a.2,row⟩ ∈ wires
    have h : good (roots s) := hRoot s
    exact (hs ▸ h) row
  · rintro (⟨⟨q,p⟩,rfl⟩ | ⟨i,⟨p,rfl⟩⟩)
    · exact ⟨(targetInitialLiveGeometry v depth lam C).place (q,p),⟨.inl q,rfl⟩,rfl⟩
    · exact ⟨targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
        (targetHadamardOperand_gate i) p,⟨.inr i,rfl⟩,rfl⟩

/-- The selected original zero and H rows have the same footprint as
the initial live bank and all future target H resources. -/
theorem targetOriginalFourWires_frozen {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      forestSelectedWires B.place (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) =
        Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C, w ∈ support i.val} := by
  intro μ v depth B R hJobs hDepth state order resources support initial hFrozen
  rw [targetOriginalFourWires]
  congr 1
  have hSupport (i : TargetHadamardIndex lam C) : support i.val =
      Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
        (targetHadamardOperand_gate i)).trans B.place) := by
    have hGate := targetHadamardOperand_gate i
    rcases hFrozen i.val with ⟨q,h,_,hActive,_,_⟩ | ⟨args,h,_,_,_⟩
    · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
      subst q
      exact hActive
    · rw [hGate] at h
      contradiction
  ext w
  exact ⟨fun ⟨i,h⟩ => ⟨i,(hSupport i).symm ▸ h⟩,fun ⟨i,h⟩ => ⟨i,hSupport i ▸ h⟩⟩

/-- Group the original selected zero and H columns into the exact
initial data product and the corresponding frozen H factors. -/
theorem targetOriginalFourProduct {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let roots := targetOriginalFourRoots v depth lam C
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      ∀ x : Qubits ambient,
        forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x =
          (∏ q, cipherBasis v R.π (pads q) false ((ambientPacketBasis initial x).1 q)) *
          ∏ i : TargetHadamardIndex lam C, resources i.val x := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resources support F jobs plans roots initial hPerm hZero hFrozen x
  have hSum :
      forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x =
      ∏ s, forestColumn F.originalWirePlacement F.preparedLeaf (roots s) x := by
    unfold forestSelectedProduct
    let f := fun a => forestColumn F.originalWirePlacement F.preparedLeaf a x
    refine Eq.trans ?_ (Finset.prod_map Finset.univ roots f)
    apply Finset.prod_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
  rw [hSum,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro q _
    exact targetOriginalZeroColumn B hSlots R.π hPerm pads q (hZero q) x
  · apply Finset.prod_congr rfl
    intro i _
    have hGate := targetHadamardOperand_gate i
    rcases hFrozen i.val with ⟨q,h,hs,hActive,hRes,hPads⟩ | ⟨args,h,_,_,_⟩
    · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
      subst q
      rw [hRes x]
      exact targetOriginalHadamardColumn B hSlots R.π hPerm i.val (targetHadamardOperand i) hGate hs hPads x
    · rw [hGate] at h
      contradiction

/-- The target-ready state combines the original surviving Four
columns, the original rooted CCZ products, and the untouched retired
amplitudes. It is the same state supplied to the original verifier. -/
theorem targetInitializedJoint_of_fourCCZProduct {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let roots := targetOriginalFourRoots v depth lam C
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      ∀ (φ residue : QState ambient),
        SupportedAwayFrom (Set.range initial ∪ targetActiveFutureWires support 0) residue →
        (∀ x, φ x = forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x *
          (∏ i : {i : Fin (compiledTargetWord lam C).length //
            ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}, resources i.val x) * residue x) →
        TargetInitializedJoint B.place resources support R.π pads φ := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resources support F jobs plans roots initial hPerm hZero
    hFrozen φ residue hSupport hFactor
  apply targetInitializedJoint_of_residue B.place resources support R.π pads φ residue hSupport
  intro x
  have hProd := targetOriginalFourProduct B hSlots R hJobs hDepth state order pads resources support hPerm hZero hFrozen x
  rw [hFactor,hProd]
  have hSplit : (∏ i : TargetHadamardIndex lam C, resources i.val x) *
      (∏ i : {i : Fin (compiledTargetWord lam C).length //
        ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}, resources i.val x) =
      targetRemainingResources resources 0 x := by
    refine (Fintype.prod_subtype_mul_prod_subtype
      (fun i : Fin (compiledTargetWord lam C).length => PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false)
      (fun i => resources i x)).trans ?_
    simp only [targetRemainingResources,Nat.zero_le,Finset.filter_true]
  rw [← hSplit]
  ac_rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalReference


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate12_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate12_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate12_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate12_Last lam C)

private theorem cvqcPrivate12_matrix_card_eq_of_traces {A B : Type} [Fintype A] [Fintype B]
    (W : Matrix B A ℂ) (h₀ : (Wᴴ*W).trace = (Fintype.card A : ℂ))
    (h₁ : (W*Wᴴ).trace = (Fintype.card B : ℂ)) :
    Fintype.card A = Fintype.card B := by
  have h := Matrix.trace_mul_comm Wᴴ W
  rw [h₀,h₁] at h
  exact_mod_cast h

private theorem cvqcPrivate12_targetCCZPauliPrepareAt_card {R : Type} [Fintype R] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Fintype.card (TargetCCZPauliRegister v split tracks R s.val) =
      Fintype.card (NativeMeasuredWord (nativeUseLayerGroupWidth v s.val) × TargetCCZPauliRegister v split tracks R (s.val+1)) := by
  let E : TargetCCZPauliRegister v split tracks R s.val ≃ NativeUseRegister v split tracks s.castSucc R :=
    Equiv.cast (congrArg (fun j : Fin 11 => NativeUseRegister v split tracks j R) (Fin.ext (min_eq_left s.isLt.le)))
  let F : TargetCCZPauliRegister v split tracks R (s.val+1) ≃ NativeUseRegister v split tracks s.succ R :=
    Equiv.cast (congrArg (fun j : Fin 11 => NativeUseRegister v split tracks j R) (Fin.ext (min_eq_left s.isLt)))
  have h := nativeUsePlacedPrepare_unitary (Ref := R) v split tracks s
  have hCard := cvqcPrivate12_matrix_card_eq_of_traces (nativeUsePlacedPrepare (Ref := R) v split tracks s)
    (by simpa only [Matrix.trace_one] using congrArg Matrix.trace h.1)
    (by simpa only [Matrix.trace_one] using congrArg Matrix.trace h.2)
  exact (Fintype.card_congr E).trans (hCard.trans (Fintype.card_congr ((Equiv.refl _).prodCongr F)).symm)

private theorem cvqcPrivate12_targetWindowMatrixMove_card_of_card {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b)
    (source : I' ≃ I) (result : J' ≃ J)
    (h : Fintype.card I = Fintype.card (NativeMeasuredWord b × J)) :
    Fintype.card I' = Fintype.card (NativeMeasuredWord a × J') :=
  (Fintype.card_congr source).trans (h.trans
    (Fintype.card_congr ((Equiv.cast (congrArg NativeMeasuredWord width)).prodCongr result)).symm)

/-- Every actual chronological preparation has the same physical
dimension before the read as its measured word times the next chart. -/
theorem targetChronologicalPrepare_card {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    Fintype.card (B k) = Fintype.card (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) := by
  intro B
  let r := targetChronologicalReadAt hk
  clear_value r
  cases r with
  | hadamard i wire hGate =>
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (targetReadGateStart lam C i.val+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast (by
        change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
        rw [← targetChronologicalHadamardSucc i wire hGate]
        exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let width : targetReadPadWidth v lam C (targetReadGateStart lam C i.val) = 1*(3*7^v+3*7^v) :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let Ref := TargetGateOutside v lam C R i
    let M := loadedHadamardPreparation v (cvqcPrivate12_Width lam C) wire Ref
    have hLoad := loadedHadamardPreparation_unitary (Ref := Ref) v (cvqcPrivate12_Width lam C) wire
    have hRead := preparePhysicalBellRead_unitary v 1 (Equiv.refl _) M (by
      constructor
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.1
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.2
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h)
    have hCard := cvqcPrivate12_matrix_card_eq_of_traces (preparePhysicalBellRead v 1 (Equiv.refl _) M)
      (by simpa only [Matrix.trace_one] using congrArg Matrix.trace hRead.1)
      (by simpa only [Matrix.trace_one] using congrArg Matrix.trace hRead.2)
    exact cvqcPrivate12_targetWindowMatrixMove_card_of_card width (e₀.trans (targetGateHadamardInput R i wire hGate))
      (e₁.trans (targetGateHadamardOutput R i wire hGate).symm) hCard
  | ccz i a d e s hGate =>
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let Ref := TargetCCZGateOutside v lam C R i op
    let : Fintype Ref := targetCCZGateOutsideFintype v R i op
    let E := targetCCZGateWindowEquiv (v := v) R i a d e hGate op split tracks (fun _ => false)
    let c₀ := Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e hGate s.val s.isLt.le)
    have hNext : B (targetReadGateStart lam C i.val+s.val+1) = TargetCCZGateWindowBasis v R i op split tracks (s.val+1) := by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+s.val+1) = _
      rw [Nat.add_assoc]
      exact targetChronologicalBasis_ccz R hOut split tracks i a d e hGate (s.val+1) s.isLt
    let c₁ := Equiv.cast hNext
    let width : targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) = nativeUseLayerGroupWidth v s.val :=
      congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s hGate)
    exact cvqcPrivate12_targetWindowMatrixMove_card_of_card width (c₀.trans (E s.val)) (c₁.trans (E (s.val+1)))
      (cvqcPrivate12_targetCCZPauliPrepareAt_card (R := Ref) split tracks s)
  | terminal i =>
    let j := cvqcPrivate12_Start lam C+i.val
    let Ref := TargetTerminalGateReference v lam C hOut R
    let e₀ := targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks i.val
    let hNext : cvqcPrivate12_Start lam C+(i.val+1) = j+1 := (Nat.add_assoc ..).symm
    let e₁ := (Equiv.cast (congrArg B hNext.symm)).trans
      ((targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks (i.val+1)).trans
        (Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C Ref) hNext)))
    have hj : j < cvqcPrivate12_Start lam C+C.outW.length := by
      change cvqcPrivate12_Start lam C+i.val < cvqcPrivate12_Start lam C+C.outW.length
      rw [← targetTerminalWires_length lam C]
      exact Nat.add_lt_add_left i.isLt _
    let terminal := targetTerminalDeleteChart v lam C Ref (Equiv.refl _) j (Nat.le_add_right ..) hj
    exact (Fintype.card_congr e₀).trans ((Fintype.card_congr terminal).trans
      (Fintype.card_congr ((Equiv.refl _).prodCongr e₁)).symm)

/-- The full chronological physical schedule preserves the uniform
Pauli reference at every actual verifier read, without inspecting the
strict refinement or trap permutation. -/
theorem targetChronologicalPrepare_reference {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (cvqcPrivate12_Last lam C) → Fin 3 → Bool) (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let W := targetChronologicalPrepare (v := v) R hOut split tracks selected none
    nativePreparedPacketReference (W k) (nativePacketUniformReference (B (k+1))) = nativePacketUniformReference (B k) :=
  nativePreparedPacketReference_uniform _
    (targetChronologicalPrepare_isometry R hOut split tracks selected k hk)
    (targetChronologicalPrepare_card R hOut split tracks k hk)

/-- The original physical read schedule and arbitrary native replies
exhaust exactly the incoming uniform ciphertext reference mass. -/
theorem targetChronologicalHistory_reference {v lam n : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (cvqcPrivate12_Last lam C) → Fin 3 → Bool) (step : ℕ → RoundStep n)
    (read : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let W := targetChronologicalPrepare (v := v) R hOut split tracks selected none
    let Ω (k : ℕ) := nativePacketUniformReference (B k)
    (∑ history : NativePacketPauliHistory m step count, refMass (Ω count)
      (nativePreparedPacketDirectHistoryOperator m step read next initial (fun k _ => W k) G count history)) =
        refMass (Ω 0) G := by
  intro B m count W Ω
  apply nativePreparedPacketDirectHistory_reference_on m step read next initial (fun k _ => W k) G Ω count
  intro k hk tr
  exact (targetChronologicalPrepare_reference R hOut split tracks selected k hk).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalResidualMass


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate13_End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

/-- The final original mask average may retain an arbitrary coherent
outside register. Its marginal is combined with the maximally mixed
physical bank before applying the same outer ciphertext operator. -/
theorem targetChronologicalResidual_rowDensity {v lam : ℕ} {C : TargetCircuit} {R : Type} {Outer : Type*}
    [Fintype R] [DecidableEq R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (G : Matrix Outer (targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate13_End lam C)) ℂ)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate13_End lam C) → ℂ) :
    let E := targetChronologicalResidualBankBasis v lam C R hOut split tracks
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (cvqcPrivate13_End lam C)
    let ρ' := (amplitudeDensity ψ).submatrix E.symm E.symm
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut, amplitudeDensity (G *ᵥ (pad s *ᵥ ψ))) =
    physicalConjugation G ((liveReference (TargetResidualPacketIndex lam C hOut → Report v)
      (traceExtracted ρ')).submatrix E E) := by
  intro E pad ρ'
  let ρ := amplitudeDensity ψ
  have hRow (s : OriginalTargetResidualPads v lam C hOut) :
      amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)) = physicalConjugation G (pad s * ρ * (pad s)ᴴ) := by
    rw [amplitudeDensity,← physicalConjugation_dyad G,← physicalConjugation_dyad (pad s)]
    rfl
  simp only [hRow,← map_sum,← map_smul]
  exact congrArg (physicalConjugation G)
    (targetChronologicalResidual_average (lam := lam) (C := C) (R := R) hOut π split tracks ρ)

/-- When the source reference has already been incorporated in the
ciphertext operator, the remaining original pads produce the uniform
reference of the entire final chronological register. -/
theorem targetChronologicalResidual_average_one {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (ρ : Matrix (targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C))
      (targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C)) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C)
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (cvqcPrivate13_End lam C)
        P * ρ * Pᴴ) = ρ.trace • nativePacketUniformReference B := by
  intro B
  let E := targetChronologicalResidualBankBasis v lam C Unit hOut split tracks
  let M : Matrix B B ℂ := (liveReference (TargetResidualPacketIndex lam C hOut → Report v)
    (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E
  have hAverage : (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (cvqcPrivate13_End lam C)
        P * ρ * Pᴴ) = M :=
    targetChronologicalResidual_average (lam := lam) (C := C) (R := Unit) hOut π split tracks ρ
  have hMix : M = ρ.trace • nativePacketUniformReference B :=
    @liveReference_reindex_trace_unit B (TargetResidualPacketIndex lam C hOut → Report v)
      inferInstance inferInstance inferInstance inferInstance E ρ
  exact hAverage.trans hMix

private theorem cvqcPrivate13_amplitudeDensity_trace_of_born {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace = (bornWeight ξ : ℂ) := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,bornWeight,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The weight of each compatible clear row is its ordinary Born
weight times the uniform-reference mass of its same complete native
ciphertext operator. This identity uses every original residual pad. -/
theorem targetChronologicalResidual_rowMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C)) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C) → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks (cvqcPrivate13_End lam C)
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (cvqcPrivate13_End lam C)
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      (∑ s : OriginalTargetResidualPads v lam C hOut, bornWeight (G *ᵥ (pad s *ᵥ ψ))) =
    (amplitudeDensity ψ).trace.re * refMass (nativePacketUniformReference B) G := by
  intro B pad
  let ρ := amplitudeDensity ψ
  have hConj (s : OriginalTargetResidualPads v lam C hOut) :
      amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)) = physicalConjugation G (pad s * ρ * (pad s)ᴴ) := by
    rw [amplitudeDensity,← physicalConjugation_dyad G,← physicalConjugation_dyad (pad s)]
    rfl
  have hMean := congrArg (physicalConjugation G)
    (targetChronologicalResidual_average_one (lam := lam) (C := C) hOut π split tracks ρ)
  have hTrace : ρ.trace.im = 0 := by
    unfold ρ amplitudeDensity
    simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_im]
  change physicalConjugation G ((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s, pad s * ρ * (pad s)ᴴ)) = _ at hMean
  simp only [map_smul,map_sum,← hConj] at hMean
  have h := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re) hMean
  change (((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s, amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)))).trace.re) =
    (ρ.trace • physicalConjugation G (nativePacketUniformReference B)).trace.re at h
  simp only [Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,Complex.mul_re,hTrace,zero_mul,sub_zero,
    cvqcPrivate13_amplitudeDensity_trace_of_born,← Complex.ofReal_sum,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero] at h
  have hScale :
      ((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹).re =
        (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
  rwa [hScale] at h

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFineHistory


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3650000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate14_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate14_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate14_Last lam C)
private abbrev cvqcPrivate14_GateEnd (lam : ℕ) (C : TargetCircuit) := physicalReadPathEnd 0 (cvqcPrivate14_Last lam C)

private theorem cvqcPrivate14_targetClearGateEnd_eq (lam : ℕ) (C : TargetCircuit) : cvqcPrivate14_GateEnd lam C = cvqcPrivate14_Last lam C := by
  change physicalReadPathEnd 0 (cvqcPrivate14_Last lam C) = _
  rw [physicalReadPathEnd_eq_add,Nat.zero_add]

/-- The fine clear data of all strict gate records and any full
terminal measurement word. Terminal answers can be recovered on
compatible original paths, but they are not needed for this sum. -/
abbrev TargetClearFineHistory (v lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v)) :=
  TargetClearGateHistory v lam C π 0 (cvqcPrivate14_Last lam C) × TargetTerminalFineWords v lam C

/-- At the final gate boundary the future bank is empty. Carry the
whole live/retired amplitude on the actual original terminal chart. -/
noncomputable def targetClearFineHistoryTerminalInput {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (ψ : TargetGateLivePast v lam C R (cvqcPrivate14_GateEnd lam C) → ℂ)
    (x : targetChronologicalBasis v lam C R hOut split tracks (cvqcPrivate14_Start lam C)) : ℂ :=
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate14_Last lam C) le_rfl)
  let z := chart x
  ψ (Equiv.cast (congrArg (TargetGateLivePast v lam C R) (cvqcPrivate14_targetClearGateEnd_eq lam C).symm) (z.1,z.2.2))

private theorem cvqcPrivate14_targetClearFineHistoryTerminalInput_closed {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool) :
    ∀ ψ : TargetGateLivePast v lam C R (cvqcPrivate14_GateEnd lam C) → ℂ,
      targetClearFineHistoryTerminalInput R hOut split tracks ψ =
        targetClearLoadedGate orders (cvqcPrivate14_Last lam C)
          (ψ ∘ Equiv.cast (congrArg (TargetGateLivePast v lam C R) (cvqcPrivate14_targetClearGateEnd_eq lam C).symm)) ∘
          Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate14_Last lam C) le_rfl) := by
  intro ψ
  funext x
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate14_Last lam C) le_rfl)
  let t := chart x
  have h (n : ℕ) (hn : n = 0) (z : targetGateFutureBasis v lam C (cvqcPrivate14_Last lam C) n) :
      targetClearGateFuture v lam C orders (cvqcPrivate14_Last lam C) n z = 1 := by
    cases hn
    rfl
  change _ = targetClearGateFuture v lam C orders (cvqcPrivate14_Last lam C) (cvqcPrivate14_Last lam C-cvqcPrivate14_Last lam C) t.2.1 * _
  rw [h _ (Nat.sub_self _),one_mul]
  rfl

/-- The final absolute gate clock transports the original arbitrary
carried state to the actual terminal input. -/
theorem targetClearFineHistoryTerminalInput_at {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool)
    (flow : ∀ j, targetChronologicalBasis v lam C R hOut split tracks j → ℂ)
    (ψ : TargetGateLivePast v lam C R (cvqcPrivate14_GateEnd lam C) → ℂ)
    (h : flow (targetReadGateStart lam C (cvqcPrivate14_GateEnd lam C)) =
      targetClearLoadedGate orders (cvqcPrivate14_GateEnd lam C) ψ ∘ Equiv.cast
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate14_GateEnd lam C) (cvqcPrivate14_targetClearGateEnd_eq lam C).le)) :
    flow (cvqcPrivate14_Start lam C) = targetClearFineHistoryTerminalInput R hOut split tracks ψ := by
  rw [cvqcPrivate14_targetClearFineHistoryTerminalInput_closed R hOut split tracks orders]
  have move (last : ℕ) (e : last = cvqcPrivate14_Last lam C) (φ : TargetGateLivePast v lam C R last → ℂ)
      (he : flow (targetReadGateStart lam C last) = targetClearLoadedGate orders last φ ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last e.le)) :
      flow (cvqcPrivate14_Start lam C) = targetClearLoadedGate orders (cvqcPrivate14_Last lam C)
        (φ ∘ Equiv.cast (congrArg (TargetGateLivePast v lam C R) e.symm)) ∘
          Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (cvqcPrivate14_Last lam C) le_rfl) := by
    cases e
    exact he
  exact move _ (cvqcPrivate14_targetClearGateEnd_eq lam C) ψ h

/-- The reduced fine history weight. The original Fourier shifts are
applied at the actual gate and terminal clocks. -/
noncomputable def targetClearFineHistoryMass {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) (r : TargetClearFineHistory v lam C π) : ℝ :=
  let gates := targetClearGateHistoryRow π split tracks mask 0 (cvqcPrivate14_Last lam C) (by rw [Nat.zero_add]) r.1 ψ
  let terminal := targetClearFineHistoryTerminalInput R hOut split tracks gates
  nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks
    (fun j => mask (cvqcPrivate14_Start lam C+j.val)) r.2 terminal)

/-- All reduced original gate histories and terminal fine rows share
one clear mass budget, even when the incoming reference is arbitrary. -/
theorem targetClearFineHistoryMass_sum_le {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) :
    (∑ r : TargetClearFineHistory v lam C π, targetClearFineHistoryMass R hOut π split tracks mask ψ r) ≤
      nativePlainMass ψ := by
  let F (φ : TargetGateLivePast v lam C R (cvqcPrivate14_GateEnd lam C) → ℂ) :=
    ∑ w : TargetTerminalFineWords v lam C, nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks
      (fun j => mask (cvqcPrivate14_Start lam C+j.val)) w (targetClearFineHistoryTerminalInput R hOut split tracks φ))
  have hF (φ : TargetGateLivePast v lam C R (cvqcPrivate14_GateEnd lam C) → ℂ) : F φ ≤ nativePlainMass φ := by
    unfold F
    rw [targetChronologicalTerminalFineRow_sum, cvqcPrivate14_targetClearFineHistoryTerminalInput_closed R hOut split tracks (fun _ _ => false),
      nativePlainMass_comp_equiv,targetClearLoadedGate_mass,nativePlainMass_comp_equiv]
  change (∑ r : TargetClearGateHistory v lam C π 0 (cvqcPrivate14_Last lam C) × TargetTerminalFineWords v lam C,
    targetClearFineHistoryMass R hOut π split tracks mask ψ r) ≤ _
  rw [Fintype.sum_prod_type]
  exact targetClearGateHistory_effect_le π split tracks mask 0 (cvqcPrivate14_Last lam C) (by rw [Nat.zero_add]) ψ F hF

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateActualTimeline


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5200000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate15_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate15_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate15_Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem cvqcPrivate15_targetClearGate_inverse_shift {n w : ℕ} (e : n = w) (y q : NativeMeasuredWord n) :
    Equiv.cast (congrArg NativeMeasuredWord e.symm)
      (Equiv.cast (congrArg NativeMeasuredWord e) y+Equiv.cast (congrArg NativeMeasuredWord e) q) = y+q := by
  cases e
  rfl

private theorem cvqcPrivate15_targetClearGate_at_cast {B : ℕ → Type} (flow : ∀ j, B j → ℂ)
    {k j : ℕ} (h : k = j) {A : Type} (E : B k = A) (ψ : A → ℂ)
    (hEdge : flow j = ψ ∘ Equiv.cast ((congrArg B h.symm).trans E)) :
    flow k = ψ ∘ Equiv.cast E := by
  cases h
  exact hEdge

/-- One actual original compiled gate consumes the exact chronological
clear rows, using the same decoded record and shifted Fourier word
that its reduced strict branch retains. -/
theorem targetClearTimeline_actualGate {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (cvqcPrivate15_Last lam C)) (hOrder : orders i = b.order i)
    (g : RealInstr (cvqcPrivate15_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (q : ∀ j, cvqcPrivate15_Label (targetReadPadWidth v lam C j)) (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (ψ : TargetGateLivePast v lam C R i → ℂ) :
    let k := targetReadGateStart lam C i.val
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let F := targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt
    let row := targetClearActualGateRow π b output i g hGate y hY
    let pass := targetClearGateBranch π split tracks i g hGate (fun j => (q j).1) row ψ
    flow k = targetClearLoadedGate orders i ψ ∘ E →
    flow (targetReadGateStart lam C (i.val+1)) = targetClearLoadedGate orders (i.val+1) pass ∘ Equiv.cast F := by
  intro k selected U word flow E F row pass hInput
  let B := targetChronologicalBasis v lam C R hOut split tracks
  cases g with
  | h wire =>
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let w := (targetStrictHadamardGateRow π b output i wire hGate y hY).val +
      targetHadamardGateMask i wire hGate (fun j => (q j).1)
    have hW : Equiv.cast (congrArg NativeMeasuredWord width.symm) w = word k :=
      cvqcPrivate15_targetClearGate_inverse_shift width (y k) (q k).1
    let nextClock := targetChronologicalHadamardSucc i wire hGate
    have hStep := targetClearLoadedGate_hadamardRow R hOut π split tracks b selected orders i wire hGate ψ w
    have hAt : flow (k+1) = targetClearLoadedGate orders (i.val+1) pass ∘
        Equiv.cast ((congrArg B nextClock.symm).trans F) := by
      change (fun z => (U k *ᵥ flow k) (word k,z)) = _
      rw [hInput,← hW]
      exact hStep
    exact cvqcPrivate15_targetClearGate_at_cast flow nextClock F _ hAt
  | ccz a d e =>
    let width (j : Fin 10) := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e j hGate)
    let mask := targetCCZGateMask i a d e hGate (fun j => (q j).1)
    let rows := targetStrictCCZGateRows π b output i a d e hGate y hY
    let T := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10).symm rows
    let Y : ∀ j, NativeMeasuredWord ((nativeUseLayerGroup j).width v) :=
      nativePacketAbsoluteWords (fun t : Fin 10 => (T t).val)
    let qLocal (j : Fin 10) : cvqcPrivate15_Label ((nativeUseLayerGroup j).width v) := (mask j,0)
    have hW (j : Fin 10) : word (k+j.val) =
        Equiv.cast (congrArg NativeMeasuredWord (width j).symm) (Y j+(qLocal j).1) := by
      have hY₁ : Y j.val = Equiv.cast (congrArg NativeMeasuredWord (width j)) (y (k+j.val)) :=
        targetStrictCCZGateRows_table π b output i a d e hGate y hY j
      have hQ₁ : (qLocal j).1 = Equiv.cast (congrArg NativeMeasuredWord (width j)) (q (k+j.val)).1 := by
        unfold qLocal mask targetCCZGateMask
        rw [dif_pos j.isLt]
      rw [hY₁,hQ₁]
      exact (cvqcPrivate15_targetClearGate_inverse_shift (width j) (y (k+j.val)) (q (k+j.val)).1).symm
    have h := targetChronologicalCCZClearTimeline R hOut π split tracks b selected i a d e hGate word χ
      qLocal (fun j => Y j) hW 10
    change flow (k+10) = targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate
      π b qLocal (fun j => Y j) (flow k) 10 at h
    rw [hInput] at h
    let nextClock := targetChronologicalCCZSucc i a d e hGate
    have hStep := targetClearLoadedGate_cczBranch R hOut π split tracks orders b i a d e hGate hOrder mask rows ψ
    have hAt : flow (k+10) = targetClearLoadedGate orders (i.val+1) pass ∘
        Equiv.cast ((congrArg B nextClock.symm).trans F) := h.trans hStep
    exact cvqcPrivate15_targetClearGate_at_cast flow nextClock F _ hAt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearRefinementRecover


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate16_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate16_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate16_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate16_Last lam C)
private abbrev cvqcPrivate16_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- The original strict gate records and complete terminal word table
retain every absolute native clear word, even across different
refinements and private gadget orders. -/
theorem targetClearActualRows_recoverWords {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetPadRefinement lam C) (u z : Qubits C.outW.length)
    (y w : ∀ j, cvqcPrivate16_Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b u ((targetReadRounds lam C)[j]?))
    (hW : ∀ j, j < (targetReadRounds lam C).length →
      w j ∈ targetRoundNativeAccept π d z ((targetReadRounds lam C)[j]?))
    (hG : ∀ i : Fin (cvqcPrivate16_Last lam C),
      targetClearActualGateRow π b u i (compiledTargetWord lam C)[i] rfl y hY =
        targetClearActualGateRow π d z i (compiledTargetWord lam C)[i] rfl w hW)
    (hT : ∀ j : Fin C.outW.length, y (cvqcPrivate16_Start lam C+j.val) = w (cvqcPrivate16_Start lam C+j.val))
    (j : Fin (targetReadRounds lam C).length) : y j.val = w j.val := by
  have hRecord (i : Fin (cvqcPrivate16_Last lam C)) (g : RealInstr (cvqcPrivate16_Width lam C))
      (hGate : (compiledTargetWord lam C)[i] = g) :
      targetClearActualGateRow π b u i g hGate y hY = targetClearActualGateRow π d z i g hGate w hW := by
    subst g
    exact hG i
  rcases targetReadRound_cases_at lam C j with ⟨i,wire,hGate,hAt,_⟩ | ⟨i,a,c,e,s,hGate,hAt,_⟩ | ⟨out,hAt,_⟩
  · let k := targetReadGateStart lam C i.val
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let read (r : TargetStrictGateRead v π (.h wire)) := r.2.val
    have h := congrArg read (hRecord i (.h wire) hGate)
    change Equiv.cast (congrArg NativeMeasuredWord width) (y k) =
      Equiv.cast (congrArg NativeMeasuredWord width) (w k) at h
    exact hAt.symm ▸ (Equiv.cast (congrArg NativeMeasuredWord width)).injective h
  · let k := targetReadGateStart lam C i.val+s.val
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a c e s hGate)
    let read (r : TargetStrictGateRead v π (.ccz a c e)) :=
      let T := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π r.1) 0 10).symm r.2
      nativePacketAbsoluteWords (fun t : Fin 10 => (T t).val) s.val
    have h := congrArg read (hRecord i (.ccz a c e) hGate)
    let EL := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10
    let ER := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (d.ccz i)) 0 10
    let L := EL.symm (targetStrictCCZGateRows π b u i a c e hGate y hY)
    let R := ER.symm (targetStrictCCZGateRows π d z i a c e hGate w hW)
    change nativePacketAbsoluteWords (fun t : Fin 10 => (L t).val) s.val =
      nativePacketAbsoluteWords (fun t : Fin 10 => (R t).val) s.val at h
    have hL : nativePacketAbsoluteWords (fun t : Fin 10 => (L t).val) s.val =
        (targetStrictCCZGateWord π b u i a c e hGate y hY s).val :=
      targetStrictCCZGateRows_table π b u i a c e hGate y hY s
    have hR : nativePacketAbsoluteWords (fun t : Fin 10 => (R t).val) s.val =
        (targetStrictCCZGateWord π d z i a c e hGate w hW s).val :=
      targetStrictCCZGateRows_table π d z i a c e hGate w hW s
    rw [hL,hR] at h
    change Equiv.cast (congrArg NativeMeasuredWord width) (y k) =
      Equiv.cast (congrArg NativeMeasuredWord width) (w k) at h
    exact hAt.symm ▸ (Equiv.cast (congrArg NativeMeasuredWord width)).injective h
  · let j' := Fin.cast (targetTerminalWires_length lam C) out
    exact hAt.symm ▸ hT j'

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeFirstHighLabels


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate17_Label (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j) × NativeMeasuredWord (m j)

theorem nativePacketHistoryLabelAt_eq_cut {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (h : ℕ) (H : NativePacketPauliHistory m step h) (i : Fin h) :
    nativePacketHistoryLabelAt m step h H i = (nativePacketHistoryCut m step H i.val).2 := by
  induction h with
  | zero => exact i.elim0
  | succ h ih =>
    obtain ⟨prev,raw,q⟩ := H
    rw [nativePacketHistoryCut_snoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,nativePacketHistoryLabelAt,Fin.lastCases_last]
    · rw [Fin.snoc_castSucc,nativePacketHistoryLabelAt,Fin.lastCases_castSucc]
      exact ih prev j

/-- The first-high test of the actual adaptive reference history is
the first-high test of its exact complete chronological Fourier tape. -/
theorem targetNativeHistoryFirstHigh_adaptive_eq {v lam : ℕ} {C : TargetCircuit} (P : Prover) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let m := targetReadPadWidth v lam C
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let h := (targetReadRounds lam C).length
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    let qAt := nativePacketAbsoluteWords (D := cvqcPrivate17_Label m) ((futureUseMasksEquiv m 0 h).symm q)
    targetNativeHistoryFirstHigh v lam C step H =
      (targetEarliestHighPacket v lam C (fun j => qAt j)).map Prod.snd := by
  intro m step h H qAt
  unfold targetNativeHistoryFirstHigh
  have hLabels : nativePacketHistoryLabelAt m step h H = fun (j : Fin h) => qAt j.val := by
    funext j
    rw [nativePacketHistoryLabelAt_eq_cut]
    have hs := nativePacketProverPauliPathEquiv_label P m start h a q j
    exact hs.trans (show qAt j.val = _ from dif_pos j.isLt).symm
  rw [hLabels]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

/-- The strict original decoder has one record per actual compiled
instruction and one output word. No label is counted at a gate of the
other kind. -/
abbrev TargetStrictDecodedTape (lam : ℕ) (C : TargetCircuit) :=
  (TargetHadamardIndex lam C → BellLabel) ×
    (TargetCCZIndex lam C → UseDecodedRecord) × Qubits C.outW.length

/-- Extend the strict gate-indexed tables to the fixed-window pad
refinement. Values outside the relevant gate kind are unused. -/
noncomputable def TargetStrictDecodedTape.padRefinement {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool) : TargetPadRefinement lam C where
  hadamard i := if h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then d.1 ⟨i,h⟩ else default
  ccz i := if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then d.2.1 ⟨i,h⟩ else default
  order i g := if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then order (⟨i,h⟩,g) else false

theorem TargetStrictDecodedTape.padRefinement_hadamard {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetHadamardIndex lam C) : (d.padRefinement order).hadamard i.val = d.1 i := by
  simp only [padRefinement,dif_pos i.property]

theorem TargetStrictDecodedTape.padRefinement_ccz {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) : (d.padRefinement order).ccz i.val = d.2.1 i := by
  simp only [padRefinement,dif_pos i.property]

theorem TargetStrictDecodedTape.padRefinement_order {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) (g : Fin 3) : (d.padRefinement order).order i.val g = order (i,g) := by
  simp only [padRefinement,dif_pos i.property]

/-- At every actual CCZ gate, the private-order reindex exposes exactly
the common fixed physical selector used in the ciphertext operator. -/
theorem TargetStrictDecodedTape.reindexed_member {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) (g : Fin 3) :
    let logical := (d.padRefinement (fun _ => false)).ccz
    let e := targetCCZOrderSelectorsEquiv lam C logical
    targetRefinedCCZMember (d.padRefinement (e.symm selected)) i.val g = selected (i,g) := by
  intro logical e
  change xor (useDecodedBit ((d.padRefinement (e.symm selected)).ccz i.val).2.2 g)
    ((d.padRefinement (e.symm selected)).order i.val g) = selected (i,g)
  rw [d.padRefinement_order (e.symm selected) i g,d.padRefinement_ccz (e.symm selected) i]
  have h := congrFun (e.apply_symm_apply selected) (i,g)
  change xor (useDecodedBit (logical i.val).2.2 g) (e.symm selected (i,g)) = selected (i,g) at h
  rw [show logical i.val = d.2.1 i from d.padRefinement_ccz (fun _ => false) i] at h
  exact h

private theorem cvqcPrivate18_nativeUseDecoded_eq_of_labels {b d : UseDecodedRecord}
    (h : ∀ s : Fin 10, nativeUseLabel b (nativeUseLayerGroup s) = nativeUseLabel d (nativeUseLayerGroup s)) : b = d := by
  apply Prod.ext
  · funext j
    fin_cases j
    · exact h 0
    · exact h 2
    · exact h 4
    · exact h 9
  · apply Prod.ext
    · funext j
      fin_cases j
      · exact h 3
      · exact h 6
      · exact h 8
    · exact Prod.ext (h 1) (Prod.ext (h 5) (h 7))

private theorem cvqcPrivate18_targetRoundNativeAccept_reindex {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    {r s : Option TargetReadRound} (e : r = s) (word : NativeMeasuredWord (targetRoundPadWidth v r)) :
    word ∈ targetRoundNativeAccept π b output r ↔
      Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) e) word ∈ targetRoundNativeAccept π b output s := by
  cases e
  rfl

/-- At a fixed complete table of clear words every compatible strict
refinement has exactly the same accepted H, CCZ and terminal records.
The hidden orders can differ and do not enter this decoding identity. -/
theorem targetStrictDecodedTape_eq_of_words {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetStrictDecodedTape lam C)
    (order order' : (TargetCCZIndex lam C × Fin 3) → Bool)
    (word : ∀ k, NativeMeasuredWord (targetReadPadWidth v lam C k))
    (hb : ∀ k, k < (targetReadRounds lam C).length →
      word k ∈ targetRoundNativeAccept π (b.padRefinement order) b.2.2 ((targetReadRounds lam C)[k]?))
    (hd : ∀ k, k < (targetReadRounds lam C).length →
      word k ∈ targetRoundNativeAccept π (d.padRefinement order') d.2.2 ((targetReadRounds lam C)[k]?)) : b = d := by
  have hClipped (k : ℕ) {r : TargetReadRound} (h : (targetReadRounds lam C)[k]? = some r) :
      let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
      w ∈ targetRoundNativeAccept π (b.padRefinement order) b.2.2 (some r) ∧
        w ∈ targetRoundNativeAccept π (d.padRefinement order') d.2.2 (some r) := by
    intro w
    have hk := (List.getElem?_eq_some_iff.mp h).choose
    exact ⟨(cvqcPrivate18_targetRoundNativeAccept_reindex π _ _ h (word k)).mp (hb k hk),
      (cvqcPrivate18_targetRoundNativeAccept_reindex π _ _ h (word k)).mp (hd k hk)⟩
  apply Prod.ext
  · funext i
    cases hGate : (compiledTargetWord lam C)[i.val] with
    | h wire =>
      let k := targetReadGateStart lam C i.val.val
      have h := targetReadRound_hadamard lam C i.val wire hGate
      obtain ⟨hB,hD⟩ := hClipped k h
      let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
      simp only [targetRoundNativeAccept,dif_pos i.val.isLt] at hB hD
      rw [b.padRefinement_hadamard order i] at hB
      rw [d.padRefinement_hadamard order' i] at hD
      let one (f : BellLabel) : UseDecodedRecord := (fun _ => f,default)
      have eB := (nativeUseGroupAcceptSet_mem_iff_decode v π (one (b.1 i)) (.hadamard 0) w).mp hB
      have eD := (nativeUseGroupAcceptSet_mem_iff_decode v π (one (d.1 i)) (.hadamard 0) w).mp hD
      exact Option.some.inj (eB.symm.trans eD)
    | ccz a c e =>
      have hi := i.property
      rw [hGate,PhysicalEmitter.gateTag] at hi
      contradiction
  · apply Prod.ext
    · funext i
      cases hGate : (compiledTargetWord lam C)[i.val] with
      | h wire =>
        have hi := i.property
        rw [hGate,PhysicalEmitter.gateTag] at hi
        exact (hi rfl).elim
      | ccz a c e =>
        apply cvqcPrivate18_nativeUseDecoded_eq_of_labels
        intro s
        let k := targetReadGateStart lam C i.val.val+s.val
        have h := targetReadRound_ccz lam C i.val a c e s hGate
        obtain ⟨hB,hD⟩ := hClipped k h
        let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
        simp only [targetRoundNativeAccept,dif_pos i.val.isLt] at hB hD
        rw [b.padRefinement_ccz order i] at hB
        rw [d.padRefinement_ccz order' i] at hD
        have eB := (nativeUseGroupAcceptSet_mem_iff_decode v π (b.2.1 i) (nativeUseLayerGroup s) w).mp hB
        have eD := (nativeUseGroupAcceptSet_mem_iff_decode v π (d.2.1 i) (nativeUseLayerGroup s) w).mp hD
        exact Option.some.inj (eB.symm.trans eD)
    · funext i
      let j := Fin.cast (targetTerminalWires_length lam C).symm i
      let k := targetReadGateStart lam C (compiledTargetWord lam C).length+j.val
      have h := targetReadRound_terminal lam C j
      obtain ⟨hB,hD⟩ := hClipped k h
      have hi : j.val < C.outW.length := i.isLt
      simp only [targetRoundNativeAccept,dif_pos hi,strictUseMeasurementWords,Finset.mem_filter,Finset.mem_univ,true_and]
        at hB hD
      exact Option.some.inj (hB.symm.trans hD)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPauliMass


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate19_End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

private theorem cvqcPrivate19_targetChronologicalPhysicalEnd (lam : ℕ) (C : TargetCircuit) :
    physicalReadPathEnd 0 (targetReadRounds lam C).length = cvqcPrivate19_End lam C := by
  rw [physicalReadPathEnd_eq_add,Nat.zero_add,targetReadRounds_length_eq,targetTerminalWires_length]

private theorem cvqcPrivate19_amplitudeDensity_trace_re_born {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace.re = bornWeight ξ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem cvqcPrivate19_targetChronologicalResidual_rowMass_at {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) {j : ℕ} (hj : j = cvqcPrivate19_End lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks j) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks j → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks j
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s j
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        (amplitudeDensity (G *ᵥ (pad s *ᵥ ψ))).trace.re) =
    (amplitudeDensity ψ).trace.re * refMass (nativePacketUniformReference B) G := by
  subst j
  simpa only [cvqcPrivate19_amplitudeDensity_trace_re_born] using targetChronologicalResidual_rowMass hOut π split tracks G ψ

/-- The accepted original Born mass on a complete native target trace
has one physical reference factor for each Pauli history. Summing the
compatible clear rows supplies its remaining scalar weight. -/
theorem targetChronological_bornReplay_pauliMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare Unit hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let raw (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    let Ω := nativePacketUniformReference (B (physicalReadPathEnd 0 count))
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    ∑ q : FutureUseMasks m 0 count,
      refMass Ω (path.fixedDirectPauliOperator W 0 count q G) *
        ∑ y : FutureUseOutcomes m raw accept 0 count,
          (amplitudeDensity (loadedSuffixPlain m B U raw accept 0 count q y ψ)).trace.re := by
  intro B m count path E W U pads raw accept Ω
  have hBorn := targetChronological_bornReplay_historyWeights hOut π split tracks cap b output P next start a tr
    hLen (1 : Matrix Unit Unit ℂ) G ψ
  refine hBorn.trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let F := path.fixedDirectPauliOperator W 0 count q G
  let φ := loadedSuffixPlain m B U raw accept 0 count q y ψ
  exact (cvqcPrivate19_targetChronologicalResidual_rowMass_at hOut π split tracks (cvqcPrivate19_targetChronologicalPhysicalEnd lam C) F φ).trans
    (mul_comm _ _)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFineRefinement


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate20_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate20_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate20_Last lam C)
private abbrev cvqcPrivate20_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- Gather an actual compatible absolute strict refinement on the
original gate clock and retain every terminal fine word. -/
noncomputable def targetClearFineHistoryOfAbsoluteWords {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, cvqcPrivate20_Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    TargetClearFineHistory v lam C π :=
  let read := targetClearActualGateReadAt π b output y hY
  (terminalReadWordsEquiv (targetClearGateReadAt v lam C π) 0 (cvqcPrivate20_Last lam C) (fun i => read (0+i.val)),
    fun j => y (cvqcPrivate20_Start lam C+j.val))

private theorem cvqcPrivate20_absoluteGateRead_cast {D : ℕ → Type} (f : ∀ j, D j) {j k : ℕ} (e : j = k) :
    Equiv.cast (congrArg D e) (f j) = f k := by
  cases e
  rfl

/-- Equality of the fine reduced histories forces equality of the
whole saved absolute word, across arbitrary differing private orders. -/
theorem targetClearFineHistoryOfAbsoluteWords_recover {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetPadRefinement lam C) (u z : Qubits C.outW.length)
    (y w : ∀ j, cvqcPrivate20_Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b u ((targetReadRounds lam C)[j]?))
    (hW : ∀ j, j < (targetReadRounds lam C).length →
      w j ∈ targetRoundNativeAccept π d z ((targetReadRounds lam C)[j]?))
    (h : targetClearFineHistoryOfAbsoluteWords π b u y hY =
      targetClearFineHistoryOfAbsoluteWords π d z w hW) :
    ∀ j : Fin (targetReadRounds lam C).length, y j.val = w j.val := by
  let left := targetClearActualGateReadAt π b u y hY
  let right := targetClearActualGateReadAt π d z w hW
  let E := terminalReadWordsEquiv (targetClearGateReadAt v lam C π) 0 (cvqcPrivate20_Last lam C)
  have hGate : E (fun i => left (0+i.val)) = E (fun i => right (0+i.val)) := congrArg Prod.fst h
  have hRead (i : Fin (cvqcPrivate20_Last lam C)) : left i.val = right i.val := by
    let transport := Equiv.cast (congrArg (targetClearGateReadAt v lam C π) (Nat.zero_add i.val))
    exact (cvqcPrivate20_absoluteGateRead_cast left (Nat.zero_add i.val)).symm.trans
      ((congrArg transport (congrFun (E.injective hGate) i)).trans (cvqcPrivate20_absoluteGateRead_cast right (Nat.zero_add i.val)))
  have hG (i : Fin (cvqcPrivate20_Last lam C)) :
      targetClearActualGateRow π b u i (compiledTargetWord lam C)[i] rfl y hY =
      targetClearActualGateRow π d z i (compiledTargetWord lam C)[i] rfl w hW := by
    rw [← targetClearActualGateReadAt_valid π b u y hY i,← targetClearActualGateReadAt_valid π d z w hW i]
    exact congrArg (Equiv.cast (targetClearGateReadAt_eq v lam C π i)) (hRead i)
  exact targetClearActualRows_recoverWords π b d u z y w hY hW hG (congrFun (congrArg Prod.snd h))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateHistoryTimeline


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4450000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate21_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate21_Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem cvqcPrivate21_terminalReadWordsEquiv_absolute_succ {D : ℕ → Type} (word : ∀ j, D j) (k h : ℕ) :
    terminalReadWordsEquiv D k (h+1) (fun j => word (k+j.val)) =
      (word k,terminalReadWordsEquiv D (k+1) h (fun j => word (k+1+j.val))) := by
  let e (j : Fin h) : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
  change (word k,terminalReadWordsEquiv D (k+1) h
    (fun j => Equiv.cast (congrArg D (e j)) (word (k+j.succ.val)))) = _
  congr 1
  apply congrArg (terminalReadWordsEquiv D (k+1) h)
  funext j
  have castWord {a c : ℕ} (he : a = c) : Equiv.cast (congrArg D he) (word a) = word c := by
    cases he
    rfl
  exact castWord (e j)

/-- Gathering the same strict data gate by gate and following the
reduced branches reproduces the original absolute clear trajectory. -/
theorem targetClearTimeline_actualGateHistory {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate21_Last lam C), orders i = b.order i)
    (q : ∀ j, cvqcPrivate21_Label (targetReadPadWidth v lam C j)) (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (k n : ℕ) (hn : k+n ≤ cvqcPrivate21_Last lam C) (ψ : TargetGateLivePast v lam C R k → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    let last := physicalReadPathEnd k n
    let hLast : last ≤ cvqcPrivate21_Last lam C := by
      change physicalReadPathEnd k n ≤ cvqcPrivate21_Last lam C
      rwa [physicalReadPathEnd_eq_add]
    let hStart : k ≤ cvqcPrivate21_Last lam C := (Nat.le_add_right k n).trans hn
    let reads := targetClearActualGateReadAt π b output y hY
    let tape := terminalReadWordsEquiv (targetClearGateReadAt v lam C π) k n (fun j => reads (k+j.val))
    let pass := targetClearGateHistoryRow π split tracks (fun j => (q j).1) k n hn tape ψ
    flow (targetReadGateStart lam C k) = targetClearLoadedGate orders k ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks k hStart) →
    flow (targetReadGateStart lam C last) = targetClearLoadedGate orders last pass ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last hLast) := by
  intro B U word flow last hLast hStart reads tape pass
  induction n generalizing k with
  | zero => exact id
  | succ n ih =>
    intro hInput
    let i : Fin (cvqcPrivate21_Last lam C) := ⟨k,by omega⟩
    let g := (compiledTargetWord lam C)[i]
    let row := targetClearActualGateRow π b output i g rfl y hY
    let next := targetClearGateBranch π split tracks i g rfl (fun j => (q j).1) row ψ
    have hNext : flow (targetReadGateStart lam C (k+1)) = targetClearLoadedGate orders (k+1) next ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (k+1) i.isLt) :=
      targetClearTimeline_actualGate R hOut π split tracks b output orders i (hOrder i) g rfl q y hY χ ψ hInput
    have hTape : tape = (reads k,terminalReadWordsEquiv (targetClearGateReadAt v lam C π) (k+1) n
        (fun j => reads (k+1+j.val))) :=
      cvqcPrivate21_terminalReadWordsEquiv_absolute_succ reads k n
    have hHead : Equiv.cast (targetClearGateReadAt_eq v lam C π i) (reads k) = row :=
      targetClearActualGateReadAt_valid π b output y hY i
    change flow (targetReadGateStart lam C last) =
      targetClearLoadedGate orders last (targetClearGateHistoryRow π split tracks (fun j => (q j).1)
        k (n+1) hn tape ψ) ∘ Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last hLast)
    rw [hTape,targetClearGateHistoryRow,hHead]
    exact ih (k+1) (by omega) next hNext

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearGateMass


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate22_Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev cvqcPrivate22_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- At all original gate reads the compatible clear words are determined
by the internal refinement. The terminal sample is absent. -/
theorem targetRoundNativeAccept_gate_output_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (z z' : Qubits C.outW.length) (j : ℕ) (hj : j < cvqcPrivate22_Start lam C) :
    targetRoundNativeAccept π b z ((targetReadRounds lam C)[j]?) =
      targetRoundNativeAccept π b z' ((targetReadRounds lam C)[j]?) := by
  have hCount : cvqcPrivate22_Start lam C ≤ (targetReadRounds lam C).length := by
    rw [targetReadRounds_length_eq]
    exact Nat.le_add_right ..
  let i : Fin (targetReadRounds lam C).length := ⟨j,hj.trans_le hCount⟩
  rcases targetReadRound_cases_at lam C i with ⟨g,wire,hGate,hAt,_⟩ | ⟨g,a,d,e,s,hGate,hAt,_⟩ | ⟨out,hAt,_⟩
  · change j = targetReadGateStart lam C g.val at hAt
    rw [hAt,targetReadRound_hadamard lam C g wire hGate]
    rfl
  · change j = targetReadGateStart lam C g.val+s.val at hAt
    rw [hAt,targetReadRound_ccz lam C g a d e s hGate]
    rfl
  · have he : j = cvqcPrivate22_Start lam C+out.val := hAt
    exact False.elim (Nat.not_lt_of_ge (he.symm ▸ Nat.le_add_right _ out.val) hj)

private theorem cvqcPrivate22_nativePlainSum_congr_decoders {B : ℕ → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (cvqcPrivate22_Word m j × B (j+1)) (B j) ℂ)
    (raw : ∀ j, cvqcPrivate22_Word m j) (A A' : ∀ j, cvqcPrivate22_Word m j → Finset (cvqcPrivate22_Word m j))
    (k h : ℕ) (hAccept : ∀ j, k ≤ j → j < k+h → A j (raw j) = A' j (raw j))
    (q : FutureUseMasks m k h) (ψ : B k → ℂ) :
    (∑ y : FutureUseOutcomes m raw A k h,
      nativePlainMass (loadedSuffixPlain m B U raw A k h q y ψ)) =
    ∑ y : FutureUseOutcomes m raw A' k h,
      nativePlainMass (loadedSuffixPlain m B U raw A' k h q y ψ) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let row (w : cvqcPrivate22_Word m k) := measuredWordSlice (A := B (k+1)) (w+q.1.1) *ᵥ (U k *ᵥ ψ)
    let value (w : cvqcPrivate22_Word m k) := ∑ y : FutureUseOutcomes m raw A (k+1) h,
      nativePlainMass (loadedSuffixPlain m B U raw A (k+1) h q.2 y (row w))
    let value' (w : cvqcPrivate22_Word m k) := ∑ y : FutureUseOutcomes m raw A' (k+1) h,
      nativePlainMass (loadedSuffixPlain m B U raw A' (k+1) h q.2 y (row w))
    change (∑ p : ↥(A k (raw k)) × FutureUseOutcomes m raw A (k+1) h,
        nativePlainMass (loadedSuffixPlain m B U raw A (k+1) h q.2 p.2 (row p.1))) =
      ∑ p : ↥(A' k (raw k)) × FutureUseOutcomes m raw A' (k+1) h,
        nativePlainMass (loadedSuffixPlain m B U raw A' (k+1) h q.2 p.2 (row p.1))
    simp only [Fintype.sum_prod_type]
    change (∑ w : ↥(A k (raw k)), value w) = ∑ w : ↥(A' k (raw k)), value' w
    rw [Finset.sum_coe_sort (A k (raw k)) value,Finset.sum_coe_sort (A' k (raw k)) value',
      hAccept k le_rfl (by omega)]
    apply Finset.sum_congr rfl
    intro w _
    exact ih (k+1) (fun j hl hu => hAccept j (by omega) (by omega)) q.2 (row w)

/-- The coefficient left by summing the strict original gate rows is
independent of the terminal output word. It uses the same raw responses
and the same native clear matrices for every terminal word. -/
theorem targetChronologicalClearGateMass_output_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (x z : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (cvqcPrivate22_Start lam C))
    (ψ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := cvqcPrivate22_Start lam C
    let path (output : Qubits C.outW.length) := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := (path x).select j ((path x).raw j)
    let accept (output : Qubits C.outW.length) (j : ℕ) (_ : cvqcPrivate22_Word m j) := (path output).accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    (∑ y : FutureUseOutcomes m select (accept x) 0 k,
        nativePlainMass (loadedSuffixPlain m B U select (accept x) 0 k q y ψ)) =
      ∑ y : FutureUseOutcomes m select (accept z) 0 k,
        nativePlainMass (loadedSuffixPlain m B U select (accept z) 0 k q y ψ) := by
  intro B m k path select accept U
  apply cvqcPrivate22_nativePlainSum_congr_decoders m U select (accept x) (accept z) 0 k _ q ψ
  intro j _ hj
  exact targetRoundNativeAccept_gate_output_eq π b x z j (by simpa only [Nat.zero_add] using hj)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeClearHistory


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3200000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate23_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate23_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- The absolute Fourier labels of the original complete ciphertext
history. No Pauli label is assigned to a reply from a different cut. -/
noncomputable def targetNativeHistoryLabel {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (j : ℕ) : cvqcPrivate23_Word v lam C j × cvqcPrivate23_Word v lam C j :=
  if hj : j < (targetReadRounds lam C).length then
    nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history ⟨j,hj⟩
  else (0,0)

theorem targetNativeHistoryLabel_at {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (j : Fin (targetReadRounds lam C).length) :
    targetNativeHistoryLabel step history j.val =
      nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history j :=
  dif_pos j.isLt

/-- The clear row sum of the original direct reference history at a
fixed strict decoded refinement. The physical report and Fourier
indices are the same ones used in its ciphertext coefficient. -/
noncomputable def targetChronologicalClearHistoryWeight {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) : ℝ :=
  let B := targetChronologicalBasis v lam C R hOut split tracks
  let m := targetReadPadWidth v lam C
  let count := (targetReadRounds lam C).length
  let q := futureUseMasksEquiv m 0 count (fun i => targetNativeHistoryLabel step history (0+i.val))
  let select (j : ℕ) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    (nativePacketHistoryCut m step history j).1
  let accept (j : ℕ) (_ : cvqcPrivate23_Word v lam C j) := targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)
  let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
  let orders (j : ℕ) := if h : j < cvqcPrivate23_Last lam C then b.order ⟨j,h⟩ else fun _ => false
  let χ : B 0 → ℂ := targetClearLoadedGate orders 0 ψ ∘
    Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  ∑ y : FutureUseOutcomes m select accept 0 count,
    nativePlainMass (loadedSuffixPlain m B U select accept 0 count q y χ)

/-- The compiled zero input at the original initial layout, with the
same coherent original retained source amplitude. -/
noncomputable def targetClearInitialCore {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (x : TargetGateLivePast v lam C R 0) : ℂ :=
  encodeRegister v (ambientWidth C.n (targetTicketBits lam C)) (Equiv.refl (Positions v))
    (fun _ => ⟨0,0⟩) (fun c (_ : Unit) => targetLogicalStateAt lam C 0 c) x.1 () * ξ x.2

theorem targetClearInitialCore_loaded {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (ξ : targetGatePastBasis v lam C R 0 → ℂ) :
    targetClearLoadedGate orders 0 (targetClearInitialCore ξ) = targetClearGateState v lam C orders 0 ξ := by
  funext x
  unfold targetClearLoadedGate targetClearInitialCore targetClearGateState
  ac_rfl

theorem targetClearInitialCore_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) : nativePlainMass (targetClearInitialCore ξ) = nativePlainMass ξ := by
  let o (j : ℕ) (g : Fin 3) := false
  calc
    _ = nativePlainMass (targetClearLoadedGate o 0 (targetClearInitialCore ξ)) :=
      (targetClearLoadedGate_mass o 0 (targetClearInitialCore ξ)).symm
    _ = _ := by rw [targetClearInitialCore_loaded,targetClearGateState_mass]

/-- The clear factor attached to the actual adaptive reference history
is zero if its first high-weight packet hits a checked trap, on the
original compiled input with its original fresh resources. -/
theorem targetChronologicalClearHistoryWeight_firstHighZero {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (aux : Fin (cvqcPrivate23_Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (fault : NativePacketHighRead v)
    (hFirst : targetNativeHistoryFirstHigh v lam C step history = some fault)
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    targetChronologicalClearHistoryWeight R hOut π split tracks cap step history b output
      (targetClearInitialCore ξ) = 0 := by
  let q := targetNativeHistoryLabel step history
  have hLabels :
      (fun i : Fin (targetReadRounds lam C).length => q i.val) = nativePacketHistoryLabelAt
        (targetReadPadWidth v lam C) step (targetReadRounds lam C).length history :=
    funext (fun j => targetNativeHistoryLabel_at step history j)
  let earliest := targetEarliestHighPacket v lam C (fun j => q j)
  have hEarliest : earliest.map Prod.snd = some fault := by
    unfold earliest
    rw [hLabels]
    exact hFirst
  obtain ⟨first,hFirst⟩ : ∃ first, earliest = some (first,fault) := by
    cases he : earliest with
    | none => simp only [he,Option.map_none,reduceCtorEq] at hEarliest
    | some pair =>
      obtain ⟨first,witness⟩ := pair
      have hw : witness = fault := Option.some.inj (by simpa only [he,Option.map_some] using hEarliest)
      exact ⟨first,congrArg (fun f => some (first,f)) hw⟩
  let orders (j : ℕ) := if h : j < cvqcPrivate23_Last lam C then b.order ⟨j,h⟩ else fun _ => false
  have hOrder (i : Fin (cvqcPrivate23_Last lam C)) : orders i = b.order i := dif_pos i.isLt
  let raw (j : ℕ) := (nativePacketHistoryCut (targetReadPadWidth v lam C) step history j).1
  unfold targetChronologicalClearHistoryWeight
  simp only [targetClearInitialCore_loaded]
  exact targetChronologicalClearMass_firstHighTrap R hOut π split tracks cap b output step (fun _ => [])
    raw orders hOrder aux ξ q first fault hFirst hTrap

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOrderReference


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate24_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- Extend the common physical member selections to the compiled
instruction table. The Hadamard entry has no selected member. -/
def targetPhysicalCCZTable {lam : ℕ} {C : TargetCircuit} (s : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (cvqcPrivate24_Last lam C)) (g : Fin 3) : Bool :=
  if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then s (⟨i,h⟩,g) else false

/-- Reindexing the original private order exposes the same actual
ciphertext matrix at every native cut, independently of the strict
decoded trajectory. -/
theorem targetChronologicalPrepare_reindexed_order {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (d : TargetStrictDecodedTape lam C) (s : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let logical := (d.padRefinement (fun _ => false)).ccz
    let e := targetCCZOrderSelectorsEquiv lam C logical
    let b := d.padRefinement (e.symm s)
    targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none =
      targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none := by
  intro logical e b
  funext k
  by_cases hk : k < (targetReadRounds lam C).length
  · let r := targetChronologicalReadAt hk
    rw [targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) none r,
      targetChronologicalPrepare_on R hOut split tracks (targetPhysicalCCZTable s) none r]
    clear_value r
    cases r with
    | hadamard i wire hGate => rfl
    | ccz i a c z j hGate =>
      have hi : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by
        simp [hGate,PhysicalEmitter.gateTag]
      have hMember : targetRefinedCCZMember b i = targetPhysicalCCZTable s i := by
        funext g
        have h := d.reindexed_member s ⟨i,hi⟩ g
        change targetRefinedCCZMember b i g = s (⟨i,hi⟩,g) at h
        rw [targetPhysicalCCZTable,dif_pos hi]
        exact h
      simp only [TargetChronologicalRead.prepare]
      rw [hMember]
    | terminal out => rfl
  · simp only [targetChronologicalPrepare,dif_neg hk]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearFineHistoryTimeline


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4050000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate25_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate25_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate25_Last lam C)
private abbrev cvqcPrivate25_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

private theorem cvqcPrivate25_nativePlainMass_at_eq {B : ℕ → Type*} [∀ j, Fintype (B j)] (flow : ∀ j, B j → ℂ)
    {i j : ℕ} (e : i = j) : nativePlainMass (flow i) = nativePlainMass (flow j) := by
  cases e
  rfl

/-- The exact clear Born factor of the original complete native
trajectory is the reduced fine-history weight, on arbitrary initial
live and retired amplitudes. -/
theorem targetClearFineHistoryMass_eq_actual {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate25_Last lam C), orders i = b.order i)
    (q : ∀ j, cvqcPrivate25_Word v lam C j × cvqcPrivate25_Word v lam C j) (y : ∀ j, cvqcPrivate25_Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let χ : B 0 → ℂ := targetClearLoadedGate orders 0 ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let flow := loadedClearTimeline U (fun j => y j+(q j).1) χ
    nativePlainMass (flow (physicalReadPathEnd 0 (targetReadRounds lam C).length)) =
      targetClearFineHistoryMass R hOut π split tracks (fun j => (q j).1) ψ
        (targetClearFineHistoryOfAbsoluteWords π b output y hY) := by
  intro B U χ flow
  let row := targetClearFineHistoryOfAbsoluteWords π b output y hY
  let passed := targetClearGateHistoryRow π split tracks (fun j => (q j).1) 0 (cvqcPrivate25_Last lam C) (by rw [Nat.zero_add]) row.1 ψ
  let k := cvqcPrivate25_Start lam C
  let h := C.outW.length
  have hGateEnd : physicalReadPathEnd 0 (cvqcPrivate25_Last lam C) ≤ cvqcPrivate25_Last lam C := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
  have hGate := targetClearTimeline_actualGateHistory R hOut π split tracks b output orders hOrder q y hY χ
    0 (cvqcPrivate25_Last lam C) (by rw [Nat.zero_add]) ψ rfl
  have hPassed : flow (targetReadGateStart lam C (physicalReadPathEnd 0 (cvqcPrivate25_Last lam C))) =
      targetClearLoadedGate orders (physicalReadPathEnd 0 (cvqcPrivate25_Last lam C)) passed ∘ Equiv.cast
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (physicalReadPathEnd 0 (cvqcPrivate25_Last lam C)) hGateEnd) :=
    hGate
  have hStart := targetClearFineHistoryTerminalInput_at R hOut split tracks orders flow passed hPassed
  have hTerm := targetClearTimeline_terminalFineRow R hOut π split tracks b q y χ
  change flow (physicalReadPathEnd k h) = targetChronologicalTerminalFineRow R hOut π split tracks
    (fun j => (q (k+j.val)).1) row.2 (flow k) at hTerm
  rw [hStart] at hTerm
  have hEnd : physicalReadPathEnd 0 (targetReadRounds lam C).length = physicalReadPathEnd k h := by
    rw [physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add,Nat.zero_add,targetReadRounds_length_eq,targetTerminalWires_length]
  exact (cvqcPrivate25_nativePlainMass_at_eq flow hEnd).trans (congrArg nativePlainMass hTerm)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearLowMass


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate26_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate26_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate26_Last lam C)
private abbrev cvqcPrivate26_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev cvqcPrivate26_Label (m : ℕ → ℕ) (j : ℕ) := cvqcPrivate26_Word m j × cvqcPrivate26_Word m j

/-- A fixed all-low native Fourier tape contributes one nonnegative
coefficient independent of the original terminal sample. The same
literal transcript and internal strict refinement are shared. -/
theorem targetChronologicalClearMass_lowCoefficient {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (cvqcPrivate26_Last lam C), orders i = b.order i)
    (aux : Fin (cvqcPrivate26_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let qAt := nativePacketAbsoluteWords (D := cvqcPrivate26_Label m) ((futureUseMasksEquiv m 0 count).symm q)
    let path (output : Qubits C.outW.length) := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := (path (fun _ => false)).select j ((path (fun _ => false)).raw j)
    let accept (output : Qubits C.outW.length) (j : ℕ) (_ : cvqcPrivate26_Word m j) := (path output).accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    targetEarliestHighPacket v lam C (fun j => qAt j) = none →
      ∃ a : ℝ, 0 ≤ a ∧ ∀ output,
        (∑ y : FutureUseOutcomes m select (accept output) 0 count,
          nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 count q y ψ₀)) =
          a * compiledTargetLaw lam C (some (List.ofFn output)) := by
  intro B m count qAt path select accept U ψ₀ hNone
  let k := cvqcPrivate26_Start lam C
  let h := C.outW.length
  let z₀ : Qubits h := fun _ => false
  have hLength : count = k+h := by
    change (targetReadRounds lam C).length = _
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  have hLow (j : ℕ) (hj : j < count) : targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (qAt j) :=
    (targetEarliestHighPacket_none v lam C (fun t => qAt t)).mp hNone ⟨j,hj⟩
  have hGateLow (j : ℕ) (hj : j < k) : targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (qAt j) :=
    hLow j (hj.trans_le (by rw [hLength]; exact Nat.le_add_right ..))
  have hTerminalLow (j : Fin h) : targetRoundLowWeight v ((targetReadRounds lam C)[k+j.val]?) (qAt (k+j.val)) :=
    hLow (k+j.val) (by rw [hLength]; exact Nat.add_lt_add_left j.isLt _)
  let prefixTape := futureUseMasksEquiv m 0 k (fun j => qAt (0+j.val))
  let gateMass (output : Qubits h) := ∑ y : FutureUseOutcomes m select (accept output) 0 k,
    nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 k prefixTape y ψ₀)
  let flat := (targetTerminalReadWord v lam C (fun j => (qAt (k+j.val)).1),
    targetTerminalReadWord v lam C (fun j => (qAt (k+j.val)).2))
  let noFlip := ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h flat j)
  let a := if noFlip then gateMass z₀ else 0
  have hNonneg : 0 ≤ gateMass z₀ := Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨a,by unfold a; split <;> first | exact hNonneg | exact le_rfl,?_⟩
  intro output
  have hGateMass : gateMass output = gateMass z₀ :=
    targetChronologicalClearGateMass_output_eq R hOut π split tracks cap b output z₀ step msg raw prefixTape ψ₀
  have hMass := (targetChronologicalClearTerminalMass R hOut π split tracks cap b output step msg raw
    orders hOrder aux ξ₀ qAt hGateLow).1 hTerminalLow
  change (∑ y : FutureUseOutcomes m select (accept output) 0 count,
    nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 count
      (futureUseMasksEquiv m 0 count (fun j => qAt (0+j.val))) y ψ₀)) =
      if noFlip then compiledTargetLaw lam C (some (List.ofFn output)) * gateMass output else 0 at hMass
  rw [show futureUseMasksEquiv m 0 count (fun j => qAt (0+j.val)) = q from
    nativePacketAbsoluteLabels_roundtrip m count q,hGateMass] at hMass
  rw [hMass]
  by_cases hp : noFlip
  · rw [if_pos hp,show a = gateMass z₀ from if_pos hp,mul_comm]
  · rw [if_neg hp,show a = 0 from if_neg hp,zero_mul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHistoryOperator


set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate27_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

theorem targetNativeHistoryLabel_eq_cut {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) (j : ℕ) :
    targetNativeHistoryLabel step H j = (nativePacketHistoryCut (targetReadPadWidth v lam C) step H j).2 := by
  by_cases hj : j < (targetReadRounds lam C).length
  · exact (targetNativeHistoryLabel_at step H ⟨j,hj⟩).trans
      (nativePacketHistoryLabelAt_eq_cut (targetReadPadWidth v lam C) step _ H ⟨j,hj⟩)
  · simp only [targetNativeHistoryLabel,nativePacketHistoryCut,dif_neg hj]

/-- The snoc history exposes the same original Fourier word, including
its original zero-based absolute cut transport. -/
theorem targetNativeHistory_masks {v lam : ℕ} {C : TargetCircuit} (P : Prover) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q :=
  nativePacketProverPauliPathEquiv_masks P (targetReadPadWidth v lam C) start (targetReadRounds lam C).length a q

private theorem cvqcPrivate27_targetResponsePauli_eq_of_record {n m : ℕ} {B : Type}
    (select : ∀ width, Qubits width → NativeMeasuredWord m)
    (left right : RoundStep n) (msg msg' : Str) (raw : Qubits left.outW.length) (raw' : Qubits right.outW.length)
    (K : Matrix (Qubits n) (NativeMeasuredWord m × B) ℂ)
    (q : NativeMeasuredWord m × NativeMeasuredWord m)
    (hRecord : (some left,msg,List.ofFn raw) = (some right,msg',List.ofFn raw')) :
    nativePacketResponsePauli left (select _) msg K raw q = nativePacketResponsePauli right (select _) msg' K raw' q := by
  have hStep : left = right := Option.some.inj (congrArg Prod.fst hRecord)
  subst right
  have hMsg : msg = msg' := congrArg (Prod.fst ∘ Prod.snd) hRecord
  have hRaw : raw = raw' := List.ofFn_injective (congrArg (Prod.snd ∘ Prod.snd) hRecord)
  subst msg'
  subst raw'
  rfl

/-- The fixed ciphertext coefficient follows only the original complete
record and the same physical word selector at every cut. -/
theorem nativeFixedDirectOperator_eq_of_records {n : ℕ} {m : ℕ → ℕ} {B : ℕ → Type}
    [∀ k, Fintype (B k)] (left right : NativePacketReadPath n m)
    (select : ∀ k width, Qubits width → cvqcPrivate27_Word m k)
    (hSelect : ∀ k, left.select k = select k _)
    (hSelect' : ∀ k, right.select k = select k _)
    (W : ∀ k, Matrix (cvqcPrivate27_Word m k × B (k+1)) (B k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) (G : Matrix (Qubits n) (B k) ℂ)
    (hRecords : left.records k h = right.records k h) :
    left.fixedDirectPauliOperator W k h q G = right.fixedDirectPauliOperator W k h q G := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    unfold NativePacketReadPath.records at hRecords
    obtain ⟨head,tail⟩ := List.cons.inj hRecords
    rw [NativePacketReadPath.fixedDirectPauliOperator,NativePacketReadPath.fixedDirectPauliOperator,hSelect,hSelect']
    rw [cvqcPrivate27_targetResponsePauli_eq_of_record (select k) _ _ _ _ _ _ _ _ head]
    exact ih (k+1) q.2 _ tail

/-- A complete physical path and its paired adaptive reference history
give the same ciphertext coefficient for any public per-cut selector. -/
theorem nativeAdaptiveReadPath_fixedDirectOperator_eq {B : ℕ → Type} [∀ k, Fintype (B k)]
    (P : Prover) (m : ℕ → ℕ) (next : Transcript → Str) (start count : ℕ) (past : Transcript)
    (a : Path P start count) (hLen : start+count ≤ P.steps.length) (q : FutureUseMasks m 0 count)
    (select : ∀ k width, Qubits width → cvqcPrivate27_Word m k) (L : NativePacketReadPath P.n m)
    (hSelect : ∀ k, L.select k = select k _) (hRecords : L.records 0 count = adaptiveRecords P next start count a past)
    (W : ∀ k, Matrix (cvqcPrivate27_Word m k × B (k+1)) (B k) ℂ) (G : Matrix (Qubits P.n) (B 0) ℂ) :
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    let read (k : ℕ) (_ : Transcript) := select k (step k).outW.length
    let e : physicalReadPathEnd 0 count = count := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    L.fixedDirectPauliOperator W 0 count q G =
      (nativePreparedPacketDirectHistoryOperator m step read next past (fun k _ => W k) G count H).submatrix id
        (Equiv.cast (congrArg B e)) := by
  intro step H read e
  let R := nativePacketHistoryReadPath m step next past H read (fun _ => ∅)
  have hHistory : R.records 0 count = adaptiveRecords P next start count a past :=
    nativePacketHistoryReadPath_adaptive_records P m start count next past a q hLen read (fun _ => ∅)
  have hTape : futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q :=
    nativePacketProverPauliPathEquiv_masks P m start count a q
  calc
    _ = R.fixedDirectPauliOperator W 0 count q G :=
      nativeFixedDirectOperator_eq_of_records L R select hSelect (fun _ => rfl) W 0 count q G
        (hRecords.trans hHistory.symm)
    _ = _ := by
      have h := nativePacketHistoryReadPath_directOperator m step next past read (fun _ => ∅)
        (fun k _ => W k) G count H
      dsimp only at h
      rw [hTape] at h
      exact h

/-- The actual original complete target path and the budget's native
snoc history have the same direct ciphertext operator. The operator
uses all original reply bits at each cut. -/
theorem targetChronologicalHistory_operator_eq {v lam : ℕ} {C : TargetCircuit} {B : ℕ → Type}
    [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C)
    (output : Qubits C.outW.length) (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length)
    (W : ∀ k, Matrix (cvqcPrivate27_Word (targetReadPadWidth v lam C) k × B (k+1)) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    let read (k : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)
    let e : physicalReadPathEnd 0 count = count := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    (targetNativePauliPath_adaptive π cap b output P next start a past).fixedDirectPauliOperator W 0 count q G =
      (nativePreparedPacketDirectHistoryOperator m step read next past (fun k _ => W k) G count H).submatrix id
        (Equiv.cast (congrArg B e)) := by
  intro m count step H read e
  let L := targetNativePauliPath_adaptive π cap b output P next start a past
  exact nativeAdaptiveReadPath_fixedDirectOperator_eq P m next start count past a hLen q
    (fun k _ => targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)) L (fun _ => rfl)
    (targetNativePauliPath_adaptive_records π cap b output P next start a past hLen) W G

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitialPadRefinement


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

/-- The complete original target tape uses the same live and fresh key
coordinates for every strict refinement and every trap permutation. -/
def targetInitialPadRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) :
    OriginalTargetPadTape π split tracks b ≃ OriginalTargetPadTape π' split tracks d :=
  (Equiv.refl _).prodCongr (targetGateFutureRefinementEquiv π π' split tracks b d 0 (compiledTargetWord lam C).length)

/-- The initial target ciphertext carries one fixed independent key
tape. Every later strict refinement starts with the same pad operator. -/
theorem targetChronologicalPad_initial_refinementEquiv {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b d : TargetPadRefinement lam C) (T : Matrix R R ℂ)
    (p : OriginalTargetPadTape π split tracks b) :
    targetChronologicalPad hOut π split tracks b T p 0 =
      targetChronologicalPad hOut π split tracks d T (targetInitialPadRefinementEquiv π π split tracks b d p) 0 := by
  let p' := targetInitialPadRefinementEquiv π π split tracks b d p
  let n := (compiledTargetWord lam C).length
  have hZero : targetReadGateStart lam C 0 = 0 := rfl
  let E : targetChronologicalBasis v lam C R hOut split tracks 0 ≃ TargetGateBoundaryBasis v lam C R 0 :=
    Equiv.cast ((congrArg (targetChronologicalBasis v lam C R hOut split tracks) hZero.symm).trans
      (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le n)))
  have hB : targetChronologicalPad hOut π split tracks b T p 0 =
      (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks b T p 0 (Nat.zero_le n) 0 hZero
  have hD : targetChronologicalPad hOut π split tracks d T p' 0 =
      (targetGateBoundaryPad π split tracks d 0 T p'.1 p'.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks d T p' 0 (Nat.zero_le n) 0 hZero
  rw [hB,show targetChronologicalPad hOut π split tracks d T (targetInitialPadRefinementEquiv π π split tracks b d p) 0 = _ from hD]
  apply congrArg (fun D : Matrix (TargetGateBoundaryBasis v lam C R 0) (TargetGateBoundaryBasis v lam C R 0) ℂ =>
    D.submatrix E E)
  change packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ
      (targetGateFuturePad π split tracks b 0 n p.2 ⊗ₖ T) =
    packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ
      (targetGateFuturePad π split tracks d 0 n (targetGateFutureRefinementEquiv π π split tracks b d 0 n p.2) ⊗ₖ T)
  rw [targetGateFuturePad_refinementEquiv π split tracks b d 0 n p.2]

end QSampVerif

end



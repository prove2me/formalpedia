-- Prove2me | Definitions.hex_55.hex_80.Def_CVQC_QuantumCircuits_0c4a2a1f24
-- name    : CVQC_QuantumCircuits_0c4a2a1f24
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:38:26.06043+00:00
-- url     : https://prove2.me/theorems/5580d723-cc94-5b6a-b1fb-5f857db4960a
-- title:
--   Marked Counter Rates
-- statement:
--   - **Marked Counter Rates.** Forget the destination counter and retain the exact attempt tag.
--   - **Formatter Spectators.** The prior abort input and its fresh carrier are fixed on a history fiber, on which the literal CNOT preserves the live amplitudes.
--   - **Arena History Weights.** An event depending on the recorded basis wires has exactly the sum of the unnormalized live weights on its distinct physical histories. Each history may carry a different live chart.
--   - **Arena Chronological History.** Raw records stay distinct even when an earlier outcome is ignored by the verifier's next request.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMarkedCounterRates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedCounterRates.lean), [Lem_QSampVerif_NativeFormatterSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFormatterSpectators.lean), [Lem_QSampVerif_NativeArenaHistoryWeights](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaHistoryWeights.lean), [Lem_QSampVerif_NativeArenaChronologicalHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaChronologicalHistory.lean), [Lem_QSampVerif_NativeArenaHistoryEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaHistoryEffects.lean), [Lem_QSampVerif_NativeArenaFairHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaFairHistory.lean), [Lem_QSampVerif_PreparationBlockProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PreparationBlockProducts.lean), [Lem_QSampVerif_NativeMarkedCounterHistoryEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedCounterHistoryEffects.lean), [Lem_QSampVerif_NativeMarkedConditionalCertificate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedConditionalCertificate.lean), [Lem_QSampVerif_NativeMarkedPrefixCounterPorts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedPrefixCounterPorts.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedCounterRates.lean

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

import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedCounterRates


set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

namespace NativeMarkedCounterTrajectory

/-- Forget the destination counter and retain the exact attempt tag. -/
noncomputable def tagMass {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) : ℝ :=
  ∑ y, X.joint i c a y

theorem tagMass_eq {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) :
    X.tagMass i c a = ∑ x : Qubits m, if X.prior i x = c ∧ X.attempt i x = a then ‖X.state (i+1) x‖ ^ 2 else 0 := by
  rw [tagMass]
  simp only [joint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : X.prior i x = c ∧ X.attempt i x = a
  · rw [if_pos hx]
    simp only [hx.1, hx.2, true_and]
    rw [Finset.sum_eq_single (X.counts (i+1) x)]
    · simp
    · intro y _ hy
      exact if_neg hy.symm
    · simp
  · have hf (y : SourceCounters (i + 1) K d) :
        ¬(X.prior i x = c ∧ X.attempt i x = a ∧ X.counts (i+1) x = y) := fun h => hx ⟨h.1, h.2.1⟩
    simp only [if_neg hx, hf, if_false, Finset.sum_const_zero]

theorem tagMass_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) : 0 ≤ X.tagMass i c a :=
  Finset.sum_nonneg fun y _ => X.joint_nonneg i c a y

/-- Both keep tags come from the same private branch choice, independently
of whether the subsequent measurement contributes a counted failure. -/
def isKeep : SourceAttempt → Bool
  | .keep | .keepFailure => true
  | .testLoss | .testWin => false

theorem tagMass_branch {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool)
    (hBranch : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x) (b : Bool) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.prior i x = c ∧ branch x = b then ‖X.state (i+1) x‖ ^ 2 else 0 := by
  cases b <;>
    simp only [Bool.false_eq_true, if_false, if_true, tagMass_eq, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;> by_cases hx : X.state (i+1) x = 0
  all_goals try { simp [hx] }
  all_goals
    rw [← hBranch x hx]
    cases X.attempt i x <;> by_cases hOld : X.prior i x = c <;> simp [hOld, isKeep]

/-- Events from the protected pre-attempt counters and the branch coin can
be transported through the whole stage before forgetting its outcomes. -/
theorem tagMass_branch_of_preservation {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool) (C : Layered m)
    (hState : X.state (i+1) = runLayered C (X.state i))
    (hRead : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x)
    (hPreserve : ∀ l ∈ C, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ x b,
      (X.prior i (Function.update x j b), branch (Function.update x j b)) = (X.prior i x, branch x)) (b : Bool) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.prior i x = c ∧ branch x = b then ‖X.state i x‖ ^ 2 else 0 := by
  rw [X.tagMass_branch i c branch hRead b, hState]
  simpa only [Prod.mk.injEq] using runLayered_preserves_history_mass (fun x => (X.prior i x, branch x))
    (c, b) C hPreserve (X.state i)

/-- The two fresh-coin branch marginals can be read before the source
call whenever the full counter/coin projection commutes with that call. -/
theorem tagMass_branch_of_commutes {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool) (C : Layered m)
    (hState : X.state (i+1) = runLayered C (X.state i))
    (hPrior : ∀ x, X.prior i x = X.counts i x)
    (hRead : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x) (b : Bool)
    (hComm : markedHistoryFiber (fun x => (X.counts i x,branch x)) (c,b) (runLayered C (X.state i)) =
      runLayered C (markedHistoryFiber (fun x => (X.counts i x,branch x)) (c,b) (X.state i))) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.counts i x = c ∧ branch x = b then ‖X.state i x‖ ^ 2 else 0 := by
  rw [X.tagMass_branch i c branch hRead b,hState]
  simp only [hPrior]
  simpa only [Prod.mk.injEq] using historyMass_eq_of_commutes C (fun x => (X.counts i x,branch x)) (c,b)
    (X.state i) hComm

noncomputable def winRate {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (q : ℝ)
    (i : ℕ) (c : SourceCounters i K d) : ℝ := X.tagMass i c .testWin / (X.mass i c * (1-q))

noncomputable def failureRate {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (q : ℝ)
    (i : ℕ) (c : SourceCounters i K d) : ℝ := X.tagMass i c .keepFailure / (X.mass i c * q)

private theorem cvqcPrivate1_ratio_partition {quiet event total : ℝ}
    (hQuiet : 0 ≤ quiet) (hEvent : 0 ≤ event) (hTotal : quiet + event = total) :
    event / total ∈ Set.Icc 0 1 ∧ total * (1 - event / total) = quiet ∧ total * (event / total) = event := by
  by_cases hz : total = 0
  · have hq : quiet = 0 := by linarith only [hQuiet, hEvent, hTotal, hz]
    have he : event = 0 := by linarith only [hQuiet, hEvent, hTotal, hz]
    simp [hq, he, hz]
  · have hPos : 0 < total := lt_of_le_of_ne (by linarith only [hQuiet, hEvent, hTotal]) (Ne.symm hz)
    have hBound : event ≤ total := by linarith only [hQuiet, hEvent, hTotal]
    have hIdentity : total * (event / total) = event := mul_div_cancel₀ _ hz
    exact ⟨⟨div_nonneg hEvent hPos.le, (div_le_one hPos).mpr hBound⟩,
      by rw [mul_sub, mul_one, hIdentity]; linarith only [hTotal], hIdentity⟩

/-- The four transition identities follow from the two fresh-coin branch
marginals. The conditional rates are zero when their conditioning mass is zero. -/
theorem normalizedRates_of_branch_masses {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (q : ℝ) (i : ℕ) (c : SourceCounters i K d)
    (hKeep : X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c * q)
    (hTest : X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c * (1-q)) :
    X.winRate q i c ∈ Set.Icc 0 1 ∧ X.failureRate q i c ∈ Set.Icc 0 1 ∧
    (∀ a, X.tagMass i c a = X.mass i c * counterAttemptRate q (X.winRate q i c) (X.failureRate q i c) a) ∧
    (X.mass i c = 0 → X.winRate q i c = 0 ∧ X.failureRate q i c = 0) := by
  obtain ⟨hP, hKeep₀, hKeep₁⟩ := cvqcPrivate1_ratio_partition (X.tagMass_nonneg i c .keep) (X.tagMass_nonneg i c .keepFailure) hKeep
  obtain ⟨hW, hTest₀, hTest₁⟩ := cvqcPrivate1_ratio_partition (X.tagMass_nonneg i c .testLoss) (X.tagMass_nonneg i c .testWin) hTest
  refine ⟨hW, hP, fun a => ?_, fun h => by simp [winRate, failureRate, h]⟩
  cases a
  · exact hKeep₀.symm.trans (mul_assoc ..)
  · exact hKeep₁.symm.trans (mul_assoc ..)
  · exact hTest₀.symm.trans (mul_assoc ..)
  · exact hTest₁.symm.trans (mul_assoc ..)

end NativeMarkedCounterTrajectory

/-- On an independent array of original keep coins, the next branch has
its exact dyadic probability conditional on any previous counter event.
The prefix weight can include arbitrary quantum Born masses, provided it
is independent of the unused coin. -/
theorem markedFreshKeep_factor {N : ℕ} (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (j : Fin N) (mass : (Fin N → Qubits bits) → ℝ)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → mass x = mass y) :
    let μ : Qubits bits → ℝ := fun _ => ((2 : ℝ)^bits)⁻¹
    (∑ x : Fin N → Qubits bits, (∏ i, μ (x i)) * mass x * (if rspChoosePreparation C₀ K d (x j) then 1 else 0)) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits * ∑ x : Fin N → Qubits bits, (∏ i, μ (x i)) * mass x := by
  dsimp only
  let μ : Qubits bits → ℝ := fun _ => ((2 : ℝ)^bits)⁻¹
  have hCard : Fintype.card (Qubits bits) = 2 ^ bits := (Fintype.card_congr (bitsEquivFin bits)).trans (Fintype.card_fin _)
  have hNorm : ∑ a, μ a = 1 := by
    simp [μ, Finset.sum_const, hCard, nsmul_eq_mul]
  have hCoin : (∑ a : Qubits bits, μ a * (if rspChoosePreparation C₀ K d a then 1 else 0)) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits := by
    simp only [μ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [rspChoosePreparation_count C₀ K d bits hC hd hdK, div_eq_mul_inv]
  rw [independentTapeCoordinate_factor j μ (fun a => if rspChoosePreparation C₀ K d a then 1 else 0) mass hNorm hBlind,
    hCoin]

open NativeLabel NativeMarkedKeepLayout in
/-- The attempt tag on a concrete marked run uses its original private keep
coin, independently of the G/B output stored by the stage. -/
theorem nativeMarkedRunAttempt_isKeep {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
    NativeMarkedCounterTrajectory.isKeep (nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i x) =
      rspIndexedChoice C₀ modes.length d coins i := by
  dsimp only [nativeMarkedRunAttempt, rspIndexedMarkedCounterReport]
  split
  · rename_i h
    rw [h]
    simp only [SourceMarkedReport.attempt]
    split <;> rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    simp only [SourceMarkedReport.attempt]
    split <;> rfl

/-- The next retained-position mark stays fresh for the dyadic physical
tape as well. Conditioning on that mark leaves its independently sampled
family law available for the G/B comparison. -/
theorem markedFreshRoundedFamily_factor {K families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin K)
    (mass : (Fin K → Bool × Option (Fin families)) → ℝ)
    (hBlind : ∀ a b, (∀ i, i ≠ j → a i = b i) → mass a = mass b)
    (v : Option (Fin families) → ℝ) :
    let μ := sourceMarkRounded coeff C r bits
    let m := FiniteDyadicRounding.law (2 ^ bits) (sourceMarkCoin r) false
    let f := FiniteDyadicRounding.law (2 ^ bits) (sourceFamilyCoin coeff C) none
    (∑ z : Fin K → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z *
        (if (z j).1 then v (z j).2 else 0)) =
      (m true * ∑ a, f a * v a) * ∑ z : Fin K → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z := by
  dsimp only
  let μ := sourceMarkRounded coeff C r bits
  let m := FiniteDyadicRounding.law (2 ^ bits) (sourceMarkCoin r) false
  let f := FiniteDyadicRounding.law (2 ^ bits) (sourceFamilyCoin coeff C) none
  have hNorm := sourceMarkRounded_sum coeff C r hC hCoeff hr.1 hr.2 bits
  have hMark : (∑ a : Bool × Option (Fin families), μ a * (if a.1 then v a.2 else 0)) = m true * ∑ a, f a * v a := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [μ, m, f, sourceMarkRounded, if_true, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero,
      add_zero, mul_assoc, Finset.mul_sum]
  rw [independentTapeCoordinate_factor j μ (fun a => if a.1 then v a.2 else 0) mass hNorm hBlind, hMark]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFormatterSpectators


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

namespace QSampVerif.NativeWireGather

open QAlgorithms QAlgorithms.Complexity

theorem run_spectatorAmplitude {n k inputs outputs : ℕ} (L : Layout n inputs outputs)
    (live : Fin k ↪ Fin n) (hInput : ∀ j, L.input j ∉ Set.range live)
    (hOutput : ∀ j, L.output j ∉ Set.range live) (x : Qubits n) (φ : QState k) :
    runLayered (circuit L) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live (gatherBasis L x) φ :=
  Steane.runLayered_spectatorAmplitude_involution live (circuit L) (gatherBasis L)
    (gatherBasis_involution L) (run_circuit L)
    (fun x v => gatherBasis_replace L live (fun j i h => hInput i ⟨j,h⟩)
      (fun j i h => hOutput i ⟨j,h⟩) x v) x φ

end QSampVerif.NativeWireGather

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The prior abort input and its fresh carrier are fixed on a history
fiber, on which the literal CNOT preserves the live amplitudes. -/
theorem priorAbortLoad_spectatorAmplitude {n rounds extra k : ℕ} (i : Fin rounds)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hOld : ∀ j : Fin rounds, j < i → attemptPlacement n rounds extra j (outcome n .abortNext) ∉ Set.range live)
    (hDest : priorAbortPort n rounds extra i ∉ Set.range live)
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    runLayered (priorAbortLoad n rounds extra i) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live (Function.update x (priorAbortPort n rounds extra i)
        (xor (x (priorAbortPort n rounds extra i)) (priorAbortRead i x))) φ := by
  let dest := priorAbortPort n rounds extra i
  let carry (y : Qubits (arenaWidth n rounds extra)) := Function.update y dest (xor (y dest) (priorAbortRead i y))
  have hOffProver (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range (proverCore n) := by
    rintro ⟨j,hj⟩
    exact (kept n).outcomeOff w hw ⟨regularTagInputWire n j,hj⟩
  have hRead (y : Qubits (arenaWidth n rounds extra)) : priorAbortRead i (carry y) = priorAbortRead i y := by
    apply priorAbortRead_agree
    intro j hj
    apply Function.update_of_ne
    exact attemptPlacement_disjoint_ancillas n rounds extra j i (ne_of_lt hj) _ _
      (hOffProver .abortNext (by decide)) (hOffProver .priorAbort (by decide))
  have hAt (y : Qubits (arenaWidth n rounds extra)) : carry y dest = xor (y dest) (priorAbortRead i y) :=
    Function.update_self _ _ _
  have hInv : Function.Involutive carry := by
    intro y
    funext j
    by_cases hj : j = dest
    · subst j
      rw [hAt (carry y),hRead,hAt y]
      cases y dest <;> cases priorAbortRead i y <;> rfl
    · exact (Function.update_of_ne hj _ _).trans (Function.update_of_ne hj _ _)
  apply Steane.runLayered_spectatorAmplitude_involution live (priorAbortLoad n rounds extra i) carry hInv
    (priorAbortLoad_apply i) _ x φ
  intro y v
  have hReadLive : priorAbortRead i (Steane.replaceBits live y v) = priorAbortRead i y :=
    priorAbortRead_agree i _ _ (fun j hj => Steane.replaceBits_outside _ _ _ _ (hOld j hj))
  have hDestLive : Steane.replaceBits live y v dest = y dest := Steane.replaceBits_outside _ _ _ _ hDest
  funext j
  by_cases hLive : j ∈ Set.range live
  · obtain ⟨u,rfl⟩ := hLive
    have hu : live u ≠ dest := fun h => hDest ⟨u,h⟩
    rw [Steane.replaceBits_inside]
    exact (Function.update_of_ne hu _ _).trans (Steane.replaceBits_inside _ _ _ _)
  · rw [Steane.replaceBits_outside _ _ _ _ hLive]
    by_cases hj : j = dest
    · subst j
      change Function.update (Steane.replaceBits live y v) dest _ dest = Function.update y dest _ dest
      rw [Function.update_self,Function.update_self,hDestLive,hReadLive]
    · exact (Function.update_of_ne hj _ _).trans
        ((Steane.replaceBits_outside _ _ _ _ hLive).trans (Function.update_of_ne hj _ _).symm)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaHistoryWeights


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical

/-- An event depending on the recorded basis wires has exactly the
sum of the unnormalized live weights on its distinct physical histories.
Each history may carry a different live chart. -/
theorem spectatorHistory_weighted {I Key : Type*} [Fintype I] {m : ℕ}
    (k : I → ℕ) (live : ∀ i, Fin (k i) ↪ Fin m) (log : I → Qubits m) (φ : ∀ i, QState (k i))
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key) (weight : Qubits m → ℝ)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → read y = key i)
    (hWeight : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → weight y = weight (log i)) :
    (∑ y, weight y * ‖(∑ i, Steane.spectatorAmplitude (live i) (log i) (φ i)) y‖^2) =
      ∑ i, weight (log i) * bornWeight (φ i) := by
  let amp (i : I) := Steane.spectatorAmplitude (live i) (log i) (φ i)
  have hSupport (i : I) (y : Qubits m) (h : read y ≠ key i) : amp i y = 0 := by
    by_contra hy
    exact h (hTrace i y (Steane.spectatorAmplitude_support (live i) (log i) (φ i) y hy))
  calc
    _ = ∑ y, ∑ i, weight y * ‖amp i y‖^2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_apply, NativeSourceRecordedStage.norm_sum_of_distinct_fibers read key amp hKey hSupport, Finset.mul_sum]
    _ = ∑ i, ∑ y, weight y * ‖amp i y‖^2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => Steane.spectatorAmplitude_weighted (live i) (log i) (φ i) weight (hWeight i))

/-- Finite replay uses the actual circuit prefix. Its report enumeration
is only used in the proof of the Born mass, and imposes no circuit cost. -/
theorem runPrefix_eq_historySum {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (start : QState (arenaWidth n rounds extra)) (R : ℕ → Type*) [∀ j, Fintype (R j)]
    (Path : ℕ → Type*) [∀ j, Fintype (Path j)]
    (split : ∀ j, Path (j+1) ≃ Path j × R j)
    (state : ∀ j, Path j → QState (arenaWidth n rounds extra))
    (hStart : start = ∑ p, state 0 p)
    (hStep : ∀ (i : Fin rounds) (p : Path i.val), runLayered ((A i).circuit i) (state i.val p) =
      ∑ r : R i.val, state (i.val+1) ((split i.val).symm (p,r))) :
    ∀ j ≤ rounds, runLayered (prefixCircuit A [] j) start = ∑ p, state j p := by
  intro j
  induction j with
  | zero =>
    intro _
    exact hStart
  | succ j ih =>
    intro hj
    let i : Fin rounds := ⟨j,hj⟩
    have hLen : j < (List.finRange rounds).length := by rw [List.length_finRange]; exact hj
    have hRun : runLayered (prefixCircuit A [] (j+1)) start =
        runLayered ((A i).circuit i) (runLayered (prefixCircuit A [] j) start) := by
      rw [prefixCircuit_run_from,prefixCircuit_run_from]
      rw [List.take_succ_eq_append_getElem hLen,List.foldl_append,List.getElem_finRange]
      rfl
    have hSum : runLayered ((A i).circuit i) (∑ p, state j p) =
        ∑ p, runLayered ((A i).circuit i) (state j p) := by
      simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear ((A i).circuit i)) (state j) Finset.univ
    rw [hRun,ih (Nat.le_of_succ_le hj),hSum]
    calc
      _ = ∑ p : Path j, ∑ r : R j, state (j+1) ((split j).symm (p,r)) :=
        Finset.sum_congr rfl (fun p _ => hStep i p)
      _ = ∑ u : Path j × R j, state (j+1) ((split j).symm u) :=
        (Fintype.sum_prod_type (fun u : Path j × R j => state (j+1) ((split j).symm u))).symm
      _ = _ := Fintype.sum_equiv (split j).symm _ _ (fun _ => rfl)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaChronologicalHistory


set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical

/-- Raw records stay distinct even when an earlier outcome is ignored
by the verifier's next request. -/
abbrev NativeArenaHistory (R : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | t+1 => NativeArenaHistory R t × R t

noncomputable instance nativeArenaHistoryFintype (R : ℕ → Type) [∀ j, Fintype (R j)] :
    ∀ t, Fintype (NativeArenaHistory R t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t+1 =>
    letI : Fintype (NativeArenaHistory R t) := nativeArenaHistoryFintype R t
    inferInstanceAs (Fintype (NativeArenaHistory R t × R t))

def nativeArenaHistoryRead {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x : Qubits m) :
    ∀ t, NativeArenaHistory R t
  | 0 => ()
  | t+1 => (nativeArenaHistoryRead read x t, read t x)

def nativeArenaHistoryGet {R : ℕ → Type} : ∀ t, NativeArenaHistory R t → (j : ℕ) → j < t → R j
  | 0, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | t+1, p, j, hj => if h : j = t then h.symm ▸ p.2
    else nativeArenaHistoryGet t p.1 j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) h)

theorem nativeArenaHistoryGet_read {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x : Qubits m)
    (t j : ℕ) (hj : j < t) : nativeArenaHistoryGet t (nativeArenaHistoryRead read x t) j hj = read j x := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ t ih =>
    by_cases h : j = t
    · subst j
      simp only [nativeArenaHistoryGet,nativeArenaHistoryRead,dif_pos rfl]
    · simpa only [nativeArenaHistoryGet,nativeArenaHistoryRead,dif_neg h] using ih (lt_of_le_of_ne (Nat.le_of_lt_succ hj) h)

theorem nativeArenaHistoryRead_agree {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x y : Qubits m)
    (t : ℕ) (h : ∀ j < t, read j x = read j y) : nativeArenaHistoryRead read x t = nativeArenaHistoryRead read y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact Prod.ext (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h t (Nat.lt_succ_self t))

/-- This path's logical live amplitude depends only on its original
reply, sign, and label history. The classical workspace is carried in
a separate basis assignment for the physical replay. -/
noncomputable def nativeArenaHistoryKet {R : ℕ → Type} {liveWidth : ℕ → ℕ}
    (next : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1))) (start : QState (liveWidth 0)) :
    ∀ t, NativeArenaHistory R t → QState (liveWidth t)
  | 0, _ => start
  | t+1, p => next t p.2 (nativeArenaHistoryKet next start t p.1)

theorem nativeArenaHistoryKet_congr {R : ℕ → Type} {liveWidth : ℕ → ℕ}
    (a b : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1))) (start : QState (liveWidth 0))
    (t : ℕ) (h : ∀ j < t, a j = b j) : nativeArenaHistoryKet a start t = nativeArenaHistoryKet b start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    have hOld := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    exact (congrFun (congrFun (h t (Nat.lt_succ_self t)) p.2) (nativeArenaHistoryKet a start t p.1)).trans
      (congrArg (b t p.2) (congrFun hOld p.1))

private noncomputable def cvqcPrivate4_nativeArenaHistoryLog {m rounds : ℕ} {R : ℕ → Type} {valid : ℕ → Qubits m → Prop}
    (advance : ∀ i : Fin rounds, { x : Qubits m // valid i.val x } → R i.val → { y : Qubits m // valid (i.val+1) y })
    (start : {x : Qubits m // valid 0 x}) : ∀ (t : ℕ), t ≤ rounds → NativeArenaHistory R t → { x : Qubits m // valid t x }
  | 0, _, _ => start
  | t+1, h, p => advance ⟨t,h⟩ (cvqcPrivate4_nativeArenaHistoryLog advance start t (Nat.le_of_succ_le h) p.1) p.2

/-- Replay the literal circuit on all prefixes with fixed initial
spectators. The same independently specified logical Kraus ket appears
in each path, and the physical saved registers read back that path. -/
theorem nativeArena_chronologicalHistory {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (R : ℕ → Type) [∀ j, Fintype (R j)] (liveWidth : ℕ → ℕ)
    (live : ∀ t, t ≤ rounds → Fin (liveWidth t) ↪ Fin (arenaWidth n rounds extra))
    (read : ∀ j, Qubits (arenaWidth n rounds extra) → R j)
    (next : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1)))
    (valid : ℕ → Qubits (arenaWidth n rounds extra) → Prop)
    (startLog : Qubits (arenaWidth n rounds extra)) (startKet : QState (liveWidth 0)) (hStart : valid 0 startLog)
    (hStep : ∀ (i : Fin rounds) (x : Qubits (arenaWidth n rounds extra)), valid i.val x →
      ∃ y : R i.val → Qubits (arenaWidth n rounds extra), (∀ r, valid (i.val+1) (y r)) ∧
        (∀ r, read i.val (y r) = r) ∧ (∀ r j, j < i.val → read j (y r) = read j x) ∧
        ∀ ψ, runLayered ((A i).circuit i) (Steane.spectatorAmplitude (live i.val i.isLt.le) x ψ) =
          ∑ r, Steane.spectatorAmplitude (live (i.val+1) i.isLt) (y r) (next i.val r ψ)) :
    ∃ log : ∀ t, t ≤ rounds → NativeArenaHistory R t → Qubits (arenaWidth n rounds extra),
      (∀ t ht p, valid t (log t ht p)) ∧ (∀ t ht p, nativeArenaHistoryRead read (log t ht p) t = p) ∧
      ∀ t ht, runLayered (prefixCircuit A [] t) (Steane.spectatorAmplitude (live 0 (Nat.zero_le _)) startLog startKet) =
        ∑ p : NativeArenaHistory R t, Steane.spectatorAmplitude (live t ht) (log t ht p) (nativeArenaHistoryKet next startKet t p) := by
  classical
  choose update hValid hRead hOlder hRun using hStep
  let m := arenaWidth n rounds extra
  let advance (i : Fin rounds) (x : { x : Qubits m // valid i.val x }) (r : R i.val) :=
    (⟨update i x.val x.property r,hValid i x.val x.property r⟩ : { y : Qubits m // valid (i.val+1) y })
  let log := cvqcPrivate4_nativeArenaHistoryLog advance (⟨startLog,hStart⟩ : { x : Qubits m // valid 0 x })
  refine ⟨fun t ht p => (log t ht p).val, fun t ht p => (log t ht p).property, ?_, ?_⟩
  · intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro ht p
      let i : Fin rounds := ⟨t,ht⟩
      let old := log t (Nat.le_of_succ_le ht) p.1
      let y := update i old.val old.property p.2
      have hEarlier := nativeArenaHistoryRead_agree read y old.val t (hOlder i old.val old.property p.2)
      exact Prod.ext (hEarlier.trans (ih _ p.1)) (hRead i old.val old.property p.2)
  · let state (t : ℕ) (p : NativeArenaHistory R t) : QState m :=
      if ht : t ≤ rounds then Steane.spectatorAmplitude (live t ht) (log t ht p).val (nativeArenaHistoryKet next startKet t p) else 0
    have hState (t : ℕ) (ht : t ≤ rounds) (p : NativeArenaHistory R t) :
        state t p = Steane.spectatorAmplitude (live t ht) (log t ht p).val (nativeArenaHistoryKet next startKet t p) := dif_pos ht
    let split (t : ℕ) : NativeArenaHistory R (t+1) ≃ NativeArenaHistory R t × R t := Equiv.refl _
    have hInitial : Steane.spectatorAmplitude (live 0 (Nat.zero_le _)) startLog startKet = ∑ p : NativeArenaHistory R 0, state 0 p := by
      rw [Fintype.sum_unique]
      exact (hState 0 (Nat.zero_le _) ()).symm
    have hBranch (i : Fin rounds) (p : NativeArenaHistory R i.val) :
        runLayered ((A i).circuit i) (state i.val p) = ∑ r : R i.val, state (i.val+1) ((split i.val).symm (p,r)) := by
      rw [hState i.val i.isLt.le p]
      let old := log i.val i.isLt.le p
      have h := hRun i old.val old.property (nativeArenaHistoryKet next startKet i.val p)
      exact h.trans (Finset.sum_congr rfl (fun r _ => (hState (i.val+1) i.isLt (p,r)).symm))
    intro t ht
    exact (runPrefix_eq_historySum A _ R (NativeArenaHistory R) split state hInitial hBranch t ht).trans
      (Finset.sum_congr rfl fun p _ => hState t ht p)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaHistoryEffects


set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical Matrix

/-- A local matrix effect on the measured prover payload commutes
with installing its fixed classical spectator assignment. -/
theorem embedOp_mulVec_spectatorAmplitude {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (x : Qubits m) (φ : QState k) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    embedOp M (core.trans live) *ᵥ Steane.spectatorAmplitude live x φ =
      Steane.spectatorAmplitude live x (embedOp M core *ᵥ φ) := by
  let wire := core.trans live
  funext y
  rw [NativeFirstSuccess.embedOp_mulVec_fiber wire M _ y,Steane.spectatorAmplitude_apply live x (embedOp M core *ᵥ φ) y]
  have hOuter (r : Qubits n) : (∀ j, j ∉ Set.range live → Steane.replaceBits wire y r j = x j) ↔
      ∀ j, j ∉ Set.range live → y j = x j := by
    have hOff (j : Fin m) (hj : j ∉ Set.range live) : j ∉ Set.range wire :=
      fun ⟨u,hu⟩ => hj ⟨core u,hu⟩
    exact ⟨fun h j hj => (Steane.replaceBits_outside wire y r j (hOff j hj)).symm.trans (h j hj),
      fun h j hj => (Steane.replaceBits_outside wire y r j (hOff j hj)).trans (h j hj)⟩
  have hRead (r : Qubits n) : Steane.replaceBits wire y r ∘ live = Steane.replaceBits core (y ∘ live) r := by
    have h := Steane.replaceBits_nested core live y (y ∘ live) r
    rw [Steane.replaceBits_restrict] at h
    exact (congrArg (fun a => a ∘ live) h.symm).trans (funext (Steane.replaceBits_inside live y _))
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,NativeFirstSuccess.embedOp_mulVec_fiber]
    apply Finset.sum_congr rfl
    intro r _
    have hCoeff := congrArg (fun v => M (y ∘ wire) r * v) (congrArg φ (hRead r))
    rw [Steane.spectatorAmplitude_apply,if_pos ((hOuter r).mpr h)]
    exact hCoeff
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r _
    rw [Steane.spectatorAmplitude_apply,if_neg (fun hr => h ((hOuter r).mp hr)),mul_zero]

private theorem cvqcPrivate5_spectatorAmplitude_eventPair {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ χ : QState k)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ y, (∀ j, j ∉ Set.range live → y j = x j) → (event y ↔ event x)) :
    (∑ y, if event y then star (Steane.spectatorAmplitude live x φ y) * Steane.spectatorAmplitude live x χ y else 0) =
      if event x then ∑ v, star (φ v) * χ v else 0 := by
  let e := wireSubsetBasisEquiv live
  let s := (e x).2
  have hSum : (∑ y, if event y then star (Steane.spectatorAmplitude live x φ y) * Steane.spectatorAmplitude live x χ y else 0) =
      ∑ v : Qubits k, if event x then star (φ v) * χ v else 0 := by
    rw [Fintype.sum_equiv e _ (fun p => if p.2 = s ∧ event x then star (φ p.1) * χ p.1 else 0)]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        simp [ht]
      · simp
    · intro y
      have hMatch : (∀ j, j ∉ Set.range live → y j = x j) ↔ (e y).2 = s :=
        ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
      by_cases h : ∀ j, j ∉ Set.range live → y j = x j
      · rw [Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply,if_pos h,if_pos h]
        exact if_congr ((hEvent y h).trans (and_iff_right ((hMatch.mp h))).symm) rfl rfl
      · rw [Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply,if_neg h,if_neg h,star_zero,zero_mul,ite_self,
          if_neg (fun z => h (hMatch.mpr z.1))]
  rw [hSum]
  split <;> simp_all

private theorem cvqcPrivate5_star_mul_sum_of_distinct_fibers {I X Key : Type*} [Fintype I]
    (read : X → Key) (key : I → Key) (φ χ : I → X → ℂ) (hKey : Function.Injective key)
    (hSupport : ∀ i x, read x ≠ key i → φ i x = 0 ∧ χ i x = 0) (x : X) :
    star (∑ i, φ i x) * (∑ i, χ i x) = ∑ i, star (φ i x) * χ i x := by
  by_cases h : ∃ i, read x = key i
  · obtain ⟨i,hi⟩ := h
    have hZero (j : I) (hj : j ≠ i) := hSupport j x (fun he => hj (hKey (he.symm.trans hi)))
    rw [Finset.sum_eq_single i (fun j _ hj => (hZero j hj).1) (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single i (fun j _ hj => (hZero j hj).2) (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single i (fun j _ hj => by simp only [(hZero j hj).2,mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)]
  · push Not at h
    simp only [(hSupport _ x (h _)).1,(hSupport _ x (h _)).2,Finset.sum_const_zero,star_zero,mul_zero]

/-- A counter-conditioned payload effect has the exact sum of its
quantum expectations on the distinguished recorded histories. -/
theorem spectatorHistory_effect {I Key : Type*} [Fintype I] {n m : ℕ}
    (k : I → ℕ) (live : ∀ i, Fin (k i) ↪ Fin m) (log : I → Qubits m) (φ : ∀ i, QState (k i))
    (core : ∀ i, Fin n ↪ Fin (k i)) (payload : Fin n ↪ Fin m) (hCore : ∀ i, (core i).trans (live i) = payload)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → (event y ↔ event (log i)))
    (M : Matrix (Qubits n) (Qubits n) ℂ) :
    let ψ := ∑ i, Steane.spectatorAmplitude (live i) (log i) (φ i)
    (∑ y, if event y then star (ψ y) * (embedOp M payload *ᵥ ψ) y else 0) =
      ∑ i, if event (log i) then ∑ v, star (φ i v) * (embedOp M (core i) *ᵥ φ i) v else 0 := by
  intro ψ
  let α (i : I) := Steane.spectatorAmplitude (live i) (log i) (φ i)
  let β (i : I) := Steane.spectatorAmplitude (live i) (log i) (embedOp M (core i) *ᵥ φ i)
  have hMul (i : I) : embedOp M payload *ᵥ α i = β i :=
    (congrArg (fun p => embedOp M p *ᵥ α i) (hCore i).symm).trans
      (embedOp_mulVec_spectatorAmplitude (core i) (live i) (log i) (φ i) M)
  have hImage : embedOp M payload *ᵥ ψ = ∑ i, β i := by
    change Matrix.toLin' (embedOp M payload) (∑ i, α i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hMul i)
  have hSupport (i : I) (y : Qubits m) (h : read y ≠ key i) : α i y = 0 ∧ β i y = 0 := by
    have hNot : ¬∀ j, j ∉ Set.range (live i) → y j = log i j := fun a => h (hTrace i y a)
    exact ⟨(Steane.spectatorAmplitude_apply (live i) (log i) _ y).trans (if_neg hNot),
      (Steane.spectatorAmplitude_apply (live i) (log i) _ y).trans (if_neg hNot)⟩
  rw [hImage]
  calc
    _ = ∑ y, ∑ i, if event y then star (α i y) * β i y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      change (if event y then star ((∑ i, α i) y) * (∑ i, β i) y else _) = _
      by_cases h : event y
      · simp only [if_pos h,Finset.sum_apply]
        exact cvqcPrivate5_star_mul_sum_of_distinct_fibers read key α β hKey hSupport y
      · simp only [if_neg h,Finset.sum_const_zero]
    _ = ∑ i, ∑ y, if event y then star (α i y) * β i y else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => cvqcPrivate5_spectatorAmplitude_eventPair (live i) (log i) _ _ event (hEvent i))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaFairHistory


set_option autoImplicit false
set_option maxRecDepth 6750
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical Matrix

theorem spectatorAmplitude_smul {k m : ℕ} (live : Fin k ↪ Fin m) (log : Qubits m) (a : ℂ) (φ : QState k) :
    Steane.spectatorAmplitude live log (a • φ) = a • Steane.spectatorAmplitude live log φ := by
  funext y
  rw [Pi.smul_apply,Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply]
  split <;> simp only [Pi.smul_apply,smul_zero]

/-- Compose the fair seed preparation and every conditional history
without making a measurement that erases a protected branch label. -/
theorem runPrefix_fairHistory_sum {I Path : Type*} [Fintype I] [Fintype Path] {n rounds extra k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra)) (t : ℕ)
    (ready : I → Qubits (arenaWidth n rounds extra)) (a : ℂ) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (log : I → Path → Qubits (arenaWidth n rounds extra)) (state : I → Path → QState k)
    (hPrepass : runLayered prepass (zeroState (arenaWidth n rounds extra)) = ∑ i, a • basisAmplitudes (ready i))
    (hHistory : ∀ i, runLayered (prefixCircuit A [] t) (basisAmplitudes (ready i)) =
      ∑ p, Steane.spectatorAmplitude live (log i p) (state i p)) :
    prefixState A prepass t = ∑ i, ∑ p, Steane.spectatorAmplitude live (log i p) (a • state i p) := by
  let U := nativeCircuitLinear (prefixCircuit A [] t)
  have hRun : prefixState A prepass t = U (runLayered prepass (zeroState (arenaWidth n rounds extra))) := by
    rw [nativeCircuitLinear_apply,prefixCircuit_run_from]
    rfl
  have hStep (i : I) : U (basisAmplitudes (ready i)) = ∑ p, Steane.spectatorAmplitude live (log i p) (state i p) :=
    (nativeCircuitLinear_apply (prefixCircuit A [] t) _).trans (hHistory i)
  calc
    _ = U (∑ i, a • basisAmplitudes (ready i)) := hRun.trans (congrArg U hPrepass)
    _ = ∑ i, U (a • basisAmplitudes (ready i)) := map_sum U _ Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hStep i,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun p _ => (spectatorAmplitude_smul live (log i p) a (state i p)).symm)

theorem bornWeight_complex_smul {k : ℕ} (a : ℂ) (φ : QState k) : bornWeight (a • φ) = ‖a‖^2 * bornWeight φ := by
  unfold bornWeight
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem sourceEffectValue_complex_smul {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (a : ℂ) (φ : QState k) :
    sourceEffectValue M (a • φ) = ‖a‖^2 * sourceEffectValue M φ := by
  simp only [sourceEffectValue_quadratic, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,star_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hNorm : star a * a = ((‖a‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
  rw [show star (φ j) * star a * (a * (M *ᵥ φ) j) =
    (star a * a) * (star (φ j) * (M *ᵥ φ) j) by ring, hNorm,Complex.re_ofReal_mul]

theorem onRegister_event {k m : ℕ} (live : Fin k ↪ Fin m) (φ : QState k) (event : Qubits k → Bool) :
    (∑ y, if event (y ∘ live) then ‖Steane.onRegister live φ y‖^2 else 0) =
      ∑ v, if event v then ‖φ v‖^2 else 0 := by
  let e := wireSubsetBasisEquiv live
  let s : {j // j ∉ Set.range live} → Bool := fun _ => false
  rw [Fintype.sum_equiv e _ (fun p => if p.2 = s ∧ event p.1 = true then ‖φ p.1‖^2 else 0)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  · intro y
    have hMatch : Steane.outsideZero live y ↔ (e y).2 = s :=
      ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
    by_cases h : Steane.outsideZero live y
    · simp only [Steane.onRegister,if_pos h,hMatch.mp h,true_and]
      rfl
    · rw [Steane.onRegister,if_neg h,norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self,
        if_neg (fun z => h (hMatch.mpr z.1))]

/-- The fair seed amplitudes give one common probability factor on
the distinct histories selected by a classical event. -/
theorem arenaFairHistory_event {I Key : Type*} [Fintype I] {m k : ℕ} (live : Fin k ↪ Fin m)
    (log : I → Qubits m) (φ : I → QState k) (a : ℂ) (read : Qubits m → Key) (key : I → Key)
    (hKey : Function.Injective key) (hTrace : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → (event y ↔ event (log i))) :
    let ψ := ∑ i, Steane.spectatorAmplitude live (log i) (a • φ i)
    (∑ y, if event y then ‖ψ y‖^2 else 0) = ‖a‖^2 * ∑ i, if event (log i) then bornWeight (φ i) else 0 := by
  intro ψ
  let w (y : Qubits m) : ℝ := if event y then 1 else 0
  have hW (i : I) (y : Qubits m) (hy : ∀ j, j ∉ Set.range live → y j = log i j) : w y = w (log i) :=
    if_congr (hEvent i y hy) rfl rfl
  have h := spectatorHistory_weighted (fun _ => k) (fun _ => live) log (fun i => a • φ i) read key hKey w hTrace hW
  calc
    _ = ∑ y, w y * ‖ψ y‖^2 := Finset.sum_congr rfl (fun y _ => by simp [w,ite_mul])
    _ = ∑ i, w (log i) * bornWeight (a • φ i) := h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [bornWeight_complex_smul]
      by_cases hi : event (log i) <;> simp [w,hi]

/-- The same fair seed factor applies to a quantum payload effect
on exactly the same selected classical event. -/
theorem arenaFairHistory_effect {I Key : Type*} [Fintype I] {n m k : ℕ} (live : Fin k ↪ Fin m)
    (core : Fin n ↪ Fin k) (log : I → Qubits m) (φ : I → QState k) (a : ℂ)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → (event y ↔ event (log i)))
    (M : Matrix (Qubits n) (Qubits n) ℂ) :
    let ψ := ∑ i, Steane.spectatorAmplitude live (log i) (a • φ i)
    (∑ y, if event y then star (ψ y) * (embedOp M (core.trans live) *ᵥ ψ) y else 0).re =
      ‖a‖^2 * ∑ i, if event (log i) then sourceEffectValue (embedOp M core) (φ i) else 0 := by
  intro ψ
  have h := spectatorHistory_effect (fun _ => k) (fun _ => live) log (fun i => a • φ i) (fun _ => core)
    (core.trans live) (fun _ => rfl) read key hKey hTrace event hEvent M
  refine (congrArg Complex.re h).trans ?_
  rw [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : event (log i)
  · rw [if_pos hi,if_pos hi,← sourceEffectValue_quadratic,sourceEffectValue_complex_smul]
  · simp only [hi,if_false,Complex.zero_re,mul_zero]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PreparationBlockProducts


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCopy
open scoped Classical

noncomputable section

def blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (φ : ι → QState n) (spectator : QState m) : QState m :=
  fun x => (∏ j, φ j (x ∘ e j)) * spectator x

private theorem cvqcPrivate7_runEmbedded_blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (c : Layered n) (φ : ι → QState n) (spectator : QState m) (j : ι)
    (hDisjoint : ∀ i ≠ j, Disjoint (Set.range (e j)) (Set.range (e i)))
    (hSpectator : ∀ x y, spectator (Steane.replaceBits (e j) x y) = spectator x) :
    runLayered (Steane.embedCircuit (e j) c) (blockProduct e φ spectator) =
      blockProduct e (Function.update φ j (runLayered c (φ j))) spectator := by
  funext x
  let untouched := (∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i)) * spectator x
  have hOn (y : Qubits n) : Steane.replaceBits (e j) x y ∘ e j = y := by
    funext t
    exact Steane.replaceBits_inside (e j) x y t
  have hOff (y : Qubits n) (i : ι) (hi : i ≠ j) : Steane.replaceBits (e j) x y ∘ e i = x ∘ e i := by
    funext t
    exact Steane.replaceBits_outside (e j) x y _ (fun h => Set.disjoint_left.mp (hDisjoint i hi) h ⟨_,rfl⟩)
  have hFiber : (fun y => blockProduct e φ spectator (Steane.replaceBits (e j) x y)) = untouched • φ j := by
    funext y
    unfold blockProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),hOn,hSpectator]
    have hProd : (∏ i ∈ Finset.univ.erase j, φ i (Steane.replaceBits (e j) x y ∘ e i)) =
        ∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i) :=
      Finset.prod_congr rfl (fun i hi => congrArg (φ i) (hOff y i (Finset.ne_of_mem_erase hi)))
    rw [hProd]
    change _ = untouched * φ j y
    unfold untouched
    ac_rfl
  rw [Steane.runEmbedded_apply,hFiber,Steane.runLayered_smul]
  unfold blockProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  have hProd : (∏ i ∈ Finset.univ.erase j, (Function.update φ j (runLayered c (φ j))) i (x ∘ e i)) =
      ∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i) :=
    Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hProd]
  change untouched * _ = _
  unfold untouched
  ac_rfl

/-- A chronological list of disjoint embedded copies acts separately on its
block factors and preserves the entire untouched spectator amplitude. -/
theorem runLayer_blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (c : Layered n) (spectator : QState m)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (Set.range (e j)) (Set.range (e i)))
    (hSpectator : ∀ j x y, spectator (Steane.replaceBits (e j) x y) = spectator x)
    (js : List ι) (hDistinct : js.Nodup) (φ : ι → QState n) :
    runLayer (js.flatMap fun j => (Steane.embedCircuit (e j) c).flatten) (blockProduct e φ spectator) =
      blockProduct e (fun j => if j ∈ js then runLayered c (φ j) else φ j) spectator := by
  induction js generalizing φ with
  | nil => simp [runLayer]
  | cons j js ih =>
    rw [List.flatMap_cons,show runLayer (_ ++ _) _ = runLayer (js.flatMap fun j => (Steane.embedCircuit (e j) c).flatten)
      (runLayer (Steane.embedCircuit (e j) c).flatten (blockProduct e φ spectator)) from List.foldl_append ..,
      ← runLayered_eq_runLayer_flatten,cvqcPrivate7_runEmbedded_blockProduct e c φ spectator j (fun i => hDisjoint i j) (hSpectator j),
      ih (List.nodup_cons.mp hDistinct).2]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp [(List.nodup_cons.mp hDistinct).1]
    · simp [hi]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedCounterHistoryEffects


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeMarkedCounterTrajectory

open QAlgorithms QAlgorithms.Complexity NativeLabel
open scoped BigOperators Classical Matrix

/-- The physically compiled common-counter event has the corresponding
weighted original-core effect on each saved logical prefix history. -/
theorem counterEffect_eq_recordedHistory {I Key : Type*} [Fintype I] {n m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (t : ℕ) (c : SourceCounters t K d)
    (live : Fin k ↪ Fin m) (core : Fin n ↪ Fin k) (payload : Fin n ↪ Fin m) (hCore : core.trans live = payload)
    (log : I → Qubits m) (φ : I → QState k) (a : ℂ) (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → read y = key p)
    (counts : I → SourceCounters t K d)
    (hCount : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → X.counts t y = counts p)
    (hState : X.state t = ∑ p, Steane.spectatorAmplitude live (log p) (a • φ p)) (E : Matrix (Qubits n) (Qubits n) ℂ) :
    (X.counterEffect t c payload E).re = ‖a‖^2 * ∑ p, if counts p = c then sourceEffectValue (embedOp E core) (φ p) else 0 := by
  let event (y : Qubits m) := X.counts t y = c
  have hRead (p : I) (y : Qubits m) (h : ∀ j, j ∉ Set.range live → y j = log p j) : event y ↔ event (log p) :=
    Iff.of_eq (congrArg (fun r => r = c) ((hCount p y h).trans (hCount p (log p) (fun _ _ => rfl)).symm))
  unfold counterEffect
  rw [hState,← hCore]
  refine (arenaFairHistory_effect live core log φ a read key hKey hTrace event hRead E).trans ?_
  apply congrArg (fun z : ℝ => ‖a‖^2 * z)
  exact Finset.sum_congr rfl (fun p _ => if_congr (Iff.of_eq (congrArg (fun r => r = c) (hCount p (log p) (fun _ _ => rfl)))) rfl rfl)

/-- The observed current test or keep tag is the exact Born mass of the
recorded history update, on the same earlier counter event. -/
theorem tagMass_eq_recordedHistory {I Key : Type*} [Fintype I] {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (t : ℕ) (c : SourceCounters t K d) (tag : SourceAttempt)
    (live : Fin k ↪ Fin m) (log : I → Qubits m) (φ : I → QState k) (a : ℂ)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → read y = key p)
    (counts : I → SourceCounters t K d) (step : I → SourceAttempt)
    (hRead : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → X.prior t y = counts p ∧ X.attempt t y = step p)
    (hState : X.state (t+1) = ∑ p, Steane.spectatorAmplitude live (log p) (a • φ p)) :
    X.tagMass t c tag = ‖a‖^2 * ∑ p, if counts p = c ∧ step p = tag then bornWeight (φ p) else 0 := by
  let event (y : Qubits m) := X.prior t y = c ∧ X.attempt t y = tag
  have hEvent (p : I) (y : Qubits m) (h : ∀ j, j ∉ Set.range live → y j = log p j) : event y ↔ event (log p) := by
    have h0 := hRead p y h
    have h1 := hRead p (log p) (fun _ _ => rfl)
    simp only [event,h0.1,h0.2,h1.1,h1.2]
  rw [tagMass_eq,hState]
  refine (arenaFairHistory_event live log φ a read key hKey hTrace event hEvent).trans ?_
  apply congrArg (fun z : ℝ => ‖a‖^2 * z)
  apply Finset.sum_congr rfl
  intro p _
  have h := hRead p (log p) (fun _ _ => rfl)
  simp only [event,h.1,h.2]

end QSampVerif.HNTest.NativeMarkedCounterTrajectory

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedConditionalCertificate


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped Matrix Classical

/-- A physically conditioned counter event gives a drift certificate
for its actual observed test and keep rates. The win branch uses the
fresh test sampler. A kept call uses a fresh finite mixture of marked
families, axes and anchors, with unnormalized mass for each recorded
G/B outcome and no loss of the bad outcome on an aborting branch. -/
noncomputable def nativeMarkedCounter_mixtureCertificate {S : QFHEScheme}
    {m width k K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (κ L bits : ℕ) (q r : ℝ) (hq : q ∈ Set.Ioo 0 1) (hc : 0 < X.mass i c)
    (first second : RoundStep k) (decode : RSPFirstDecoder)
    (payload : Fin k ↪ Fin m) (placed : Fin k ↪ Fin width) (event : Fin width)
    (hDisjoint : ∀ j, placed j ≠ event) (program : Layered width)
    (hEffect : ∀ E, acceptedEffect placed event (runLayered program (zeroState width)) E = X.counterEffect i c payload E)
    (b : ℕ) (weight : Fin b → ℝ) (hWeight : ∀ j, 0 ≤ weight j) (hSum : ∑ j, weight j ≤ 1)
    (anchor : Fin b → Fin 9) (axes : Fin b → Fin 9 → Axis) (active : Fin b → Bool)
    (hTest : X.tagMass i c .testWin = (1-q) *
      (X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits+120) first second decode)).re)
    (hKeep : X.tagMass i c .keepFailure = q * ∑ j : Fin b, weight j *
      (if active j then r * (X.counterEffect i c payload
        (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j))).re else 0)) :
    SourceCounterEventMixtureCircuit S κ L bits r (X.mass i c) (X.winRate q i c) (X.failureRate q i c) := by
  let p := X.mass i c
  let w := (X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits+120) first second decode)).re / p
  let C : SourceCounterEventCircuit S κ L bits r p w 0 :=
    X.counterEventCertificate i c κ L bits r first second decode payload placed event hDisjoint program hEffect
  have hW : X.winRate q i c = w := by
    unfold NativeMarkedCounterTrajectory.winRate w p
    rw [hTest]
    field_simp [hc.ne', sub_ne_zero.mpr (Ne.symm hq.2.ne)]
  let base : SourceCounterEventCircuit S κ L bits r p (X.winRate q i c) 0 := { C with winRate := hW.trans C.winRate }
  refine { base := base
           branches := b
           weight := weight
           weightNonneg := hWeight
           weightSum := hSum
           anchor := anchor
           axes := axes
           active := active
           failureRate := ?_ }
  have hConditional (M : Matrix (Qubits k) (Qubits k) ℂ) :
      conditionalEffect placed event (runLayered program (zeroState width)) M =
        (X.counterEffect i c payload M).re / p := by
    unfold conditionalEffect
    rw [Complex.div_ofReal_re,hEffect,show eventProbability event (runLayered program (zeroState width)) = p from C.eventMass]
  have hF : X.failureRate q i c = (∑ j : Fin b, weight j * (if active j then r *
      (X.counterEffect i c payload (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j))).re else 0)) / p := by
    unfold NativeMarkedCounterTrajectory.failureRate p
    rw [hKeep]
    field_simp [hc.ne',hq.1.ne']
  change X.failureRate q i c = ∑ j, weight j * (if active j then r * conditionalEffect placed event
    (runLayered program (zeroState width)) (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j)) else 0)
  rw [hF,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [hConditional]
  cases active j <;> simp [div_eq_mul_inv,mul_assoc]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedPrefixCounterPorts


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate MarkedRuntimeAttempt Turing HonestSourceEval

/-- The event word is gathered from the physical seed and all completed
raw and signed-outcome records, with a blank abort bit at clock zero. -/
def markedPrefixCounterWord {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str) :
    Template (arenaWidth n N extra) :=
  rspMarkedCounterTemplate
    (rspCounterTemplate (seed.trans (arenaTail n N extra)) (rawReplyRows A i) clip C₀ d κ L bits i modes code input)
    (List.ofFn (fun j => arenaTail n N extra (marks j))) (markedFailureWires n N extra i)
    (prefixAbortWire n N extra zero i)

private theorem cvqcPrivate10_markedCounter_tail_ne_core (n N extra : ℕ) (j : Fin extra) (k : Fin n) :
    arenaTail n N extra j ≠ arenaCore n N extra k := by
  intro h
  have hv := congrArg Fin.val h
  change n+326*N+j.val = k.val at hv
  omega

private theorem cvqcPrivate10_markedCounter_outcome_ne_core (n N extra : ℕ) (i : Fin N) (w : NativeMarkedOutcome.Wire)
    (hw : w ≠ .good) (k : Fin n) :
    attemptPlacement n N extra i (outcome n w) ≠ arenaCore n N extra k := by
  rw [← attemptPlacement_core n N extra i k]
  intro h
  apply (kept n).outcomeOff w hw
  exact ⟨regularTagInputWire n k,(attemptPlacement n N extra i).injective h.symm⟩

private theorem cvqcPrivate10_markedCounter_reply_off_core {n N extra : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (row : List (Fin (arenaWidth n N extra)))
    (hRow : row ∈ rawReplyRows A i) (wire : Fin (arenaWidth n N extra)) (hWire : wire ∈ row) (k : Fin n) :
    wire ≠ arenaCore n N extra k := by
  unfold rawReplyRows at hRow
  obtain ⟨j,_,hRow⟩ := List.mem_flatMap.mp hRow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl
  · obtain ⟨l,hl⟩ := List.mem_ofFn.mp hWire
    rw [← hl]
    exact cvqcPrivate10_markedCounter_tail_ne_core _ _ _ _ k
  · obtain ⟨l,hl⟩ := List.mem_ofFn.mp hWire
    rw [← hl]
    exact cvqcPrivate10_markedCounter_tail_ne_core _ _ _ _ k

/-- The compiled common counter event does not modify its value when
the actual prover payload is replaced. Only the physical protected
tape, reply banks, failure history and abort carrier are read. -/
theorem markedPrefixCounterWord_payload_free {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (x : Qubits (arenaWidth n N extra)) (v : Qubits n) :
    let w := markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input
    instantiate (Steane.replaceBits (arenaCore n N extra) x v) w = instantiate x w := by
  have hOld (x : Qubits (arenaWidth n N extra)) (v : Qubits n) :
      let w := rspCounterTemplate (seed.trans (arenaTail n N extra)) (rawReplyRows A i)
        clip C₀ d κ L bits i modes code input
      instantiate (Steane.replaceBits (arenaCore n N extra) x v) w = instantiate x w :=
    rspCounterTemplate_payload_free _ _ _ _ _ _ _ _ _ _ _ _ V hClip _
      (fun j k => cvqcPrivate10_markedCounter_tail_ne_core n N extra (seed j) k)
      (cvqcPrivate10_markedCounter_reply_off_core A i) x v
  intro w
  apply rspMarkedCounterTemplate_payload_free _ _ _ _ _ hOld _ _ _ x v
  · intro a ha k
    obtain ⟨j,h⟩ := List.mem_ofFn.mp ha
    rw [← h]
    exact cvqcPrivate10_markedCounter_tail_ne_core _ _ _ _ k
  · intro a ha k
    unfold markedFailureWires at ha
    obtain ⟨j,_,h⟩ := List.mem_map.mp ha
    rw [← h]
    exact cvqcPrivate10_markedCounter_outcome_ne_core _ _ _ j .failure (by decide) k
  · intro k
    cases i with
    | zero => exact cvqcPrivate10_markedCounter_tail_ne_core n N extra zero k
    | succ i =>
      simp only [prefixAbortWire]
      by_cases hi : i < N
      · rw [dif_pos hi]
        exact cvqcPrivate10_markedCounter_outcome_ne_core _ _ _ ⟨i,hi⟩ .abortNext (by decide) k
      · rw [dif_neg hi]
        exact cvqcPrivate10_markedCounter_tail_ne_core n N extra zero k

/-- The single executable output word for any occupied marked prefix
uses its exact typed counters once the local physical failure and abort
records are read from their chronological placements. -/
theorem markedPrefixCounterWord_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {n N extra seedWidth : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
        (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
        (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip) (_hi : i ≤ N)
        (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ j, x (arenaTail n N extra (marks j)) = tape.marks j) →
        x (arenaTail n N extra zero) = false →
        let coins := fun t => rspAttemptCoinsAt S κ L bits t (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
        let decode := sourceFirstDecoder code
        let Counts t := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) t x
        (∀ j < i, outcomeRead x .failure j =
          (rspIndexedMarkedCounterReport decode C₀ d modes coins (rawReply A clip x) tape
            (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) j (Counts j).keeps.val).countedFailure (Counts j)) →
        (∀ j < i, outcomeRead x .abortNext j = (Counts (j+1)).aborted) →
        f (instantiate x (markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input)) =
          rspMarkedCounterWord (min modes.length (Counts i).keeps.val) (Counts i).tests.val (Counts i).wins.val
            (Counts i).marks.val (Counts i).failures.val (Counts i).aborted := by
  obtain ⟨f,⟨M⟩,hM⟩ := nativeMarkedCounterOfTape_program hS
  refine ⟨f,M,?_⟩
  intro n N extra seedWidth A i C₀ d κ L bits clip modes seed marks zero code input V hClip hi x tape
    hC hd hK hMarks hZero coins decode Counts hFailure hAbort
  have hFailures := nativeMarkedFailureWires_tally A i hi decode C₀ d κ L bits clip modes seed x tape hFailure
  have hAborted := prefixAbortWire_read A zero i hi decode C₀ d κ L bits clip modes seed tape x hZero hAbort
  have h := hM A i hi C₀ d κ L bits clip modes seed marks (markedFailureWires n N extra i)
    (prefixAbortWire n N extra zero i) code input V hClip x tape hC hd hK hMarks hFailures hAborted
  let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) i
  obtain ⟨_,hTest,hWin,hKept⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins (rawReply A clip x) tape
    (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) i
  change f (instantiate x (markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input)) =
    rspMarkedCounterWord log.retained.length log.tests log.wins (Counts i).marks.val (Counts i).failures.val (Counts i).aborted at h
  change (Counts i).tests.val = log.tests at hTest
  change (Counts i).wins.val = log.wins at hWin
  change log.retained.length = min modes.length (Counts i).keeps.val at hKept
  rw [hKept,← hTest,← hWin] at h
  exact h

end QSampVerif.HNTest.NativeLabel

end



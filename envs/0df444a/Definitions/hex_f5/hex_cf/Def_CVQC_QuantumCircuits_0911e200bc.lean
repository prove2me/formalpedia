-- Prove2me | Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
-- name    : CVQC_QuantumCircuits_0911e200bc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:22:10.516342+00:00
-- url     : https://prove2.me/theorems/f5cffd55-15d0-5898-8521-af3d1657d190
-- title:
--   Native counter comparison and adaptive recorded circuit paths
-- statement:
--   - **Counter Comparison.** The exact comparison removes the portion of the win rate above the optimal score.
--   - **Adaptive Placement.** Place a whole native continuation on ordered wires of a persistent larger prover core. The untouched coordinates stay available as spectators.
--   - **Adaptive Recorded Path.** The physical report is used as a literal list. A word with a wrong length projects to zero because no basis assignment reports that word.
--   - **Adaptive Copy Product.** Each copy has a persistent ordered bank that can become entangled internally while remaining factored from the other copies.
--
--   The corresponding formal source files are [Lem_QSampVerif_CounterComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CounterComparison.lean), [Lem_QSampVerif_NativeAdaptivePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptivePlacement.lean), [Lem_QSampVerif_NativeAdaptiveRecordedPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveRecordedPath.lean), [Lem_QSampVerif_NativeAdaptiveCopyProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveCopyProduct.lean), [Lem_QSampVerif_ProjectedTwirlKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProjectedTwirlKraus.lean), [Lem_QSampVerif_NativeAdaptiveRecordIndices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveRecordIndices.lean), [Lem_QSampVerif_NativePrefixPhysicalConditioning](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePrefixPhysicalConditioning.lean), [Lem_QSampVerif_WeightedSourceMoment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_WeightedSourceMoment.lean), [Lem_QSampVerif_NativeFactorizableAcceptance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFactorizableAcceptance.lean), [Lem_QSampVerif_PhysicalGateRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PhysicalGateRecords.lean), [Lem_QSampVerif_NativePacketPublicContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPublicContinuation.lean), [Lem_QSampVerif_NativeAdaptivePathJoin](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptivePathJoin.lean), [Lem_QSampVerif_NativeAdaptiveCounterfactual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveCounterfactual.lean), [Lem_QSampVerif_FiniteNativeSignedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteNativeSignedOutput.lean), [Lem_QSampVerif_NativeAdaptiveAcceptedCounterfactual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveAcceptedCounterfactual.lean), [Lem_QSampVerif_NativePhysicalSignedComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePhysicalSignedComposition.lean), [Lem_QSampVerif_NativePhysicalCanonicalMarkedAnswers](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePhysicalCanonicalMarkedAnswers.lean), [Lem_QSampVerif_NativePhysicalMarkedFrameBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePhysicalMarkedFrameBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CounterComparison.lean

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

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_dd.hex_d4.Def_CVQC_Authentication_a603d9090f
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CounterComparison


set_option autoImplicit false

namespace QSampVerif

/-- The exact comparison removes the portion of the win rate above the optimal score. -/
def clippedWin (ω w : ℝ) : ℝ := min w ω

/-- The exact comparison removes up to the failure slack from the failure rate. -/
def clippedFailure (r ε p : ℝ) : ℝ := max (p - r * ε) 0

theorem counter_clip_rates (ω w p r C₀ ε : ℝ)
    (hω : ω ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hApproxWin : w ≤ ω + ε) (hApproxFailure : p ≤ r * C₀ * (ω - w) + r * ε) :
    (clippedWin ω w ∈ Set.Icc 0 ω ∧ 0 ≤ w - clippedWin ω w ∧ w - clippedWin ω w ≤ ε) ∧
      (clippedFailure r ε p ∈ Set.Icc 0 (r * C₀ * (ω - clippedWin ω w)) ∧
        0 ≤ p - clippedFailure r ε p ∧ p - clippedFailure r ε p ≤ r * ε) := by
  have hWin : clippedWin ω w ≤ w := min_le_left _ _
  have hScore : clippedWin ω w ≤ ω := min_le_right _ _
  have hSlack : 0 ≤ r * ε := mul_nonneg hr.1 hε
  have hProd : 0 ≤ r * C₀ := mul_nonneg hr.1 hC
  refine ⟨⟨⟨le_min hw.1 hω.1, hScore⟩, sub_nonneg.mpr hWin, ?_⟩, ?_⟩
  · unfold clippedWin
    rcases le_total w ω with hwω | hωw
    · rw [min_eq_left hwω, sub_self]
      exact hε
    · rw [min_eq_right hωw]
      linarith
  refine ⟨⟨le_max_right _ _, ?_⟩, ?_, ?_⟩
  · unfold clippedFailure
    apply max_le
    · calc
        p - r * ε ≤ r * C₀ * (ω - w) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hWin ω) hProd
    · exact mul_nonneg hProd (sub_nonneg.mpr hScore)
  · unfold clippedFailure
    exact sub_nonneg.mpr (max_le (sub_le_self _ hSlack) hp.1)
  · have h := le_max_left (p - r * ε) 0
    unfold clippedFailure
    linarith

private noncomputable def cvqcPrivate1_pushCounterMass {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) (mass : S → ℝ) (y : S) : ℝ :=
  ∑ x, if f x = y then mass x else 0

private lemma cvqcPrivate1_pushCounterMass_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) {mass : S → ℝ} (h : ∀ x, 0 ≤ mass x) (y : S) :
    0 ≤ cvqcPrivate1_pushCounterMass f mass y :=
  Finset.sum_nonneg fun x _ => by split <;> simp [h x]

private lemma cvqcPrivate1_sum_pushCounterMass {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) (mass : S → ℝ) : ∑ y, cvqcPrivate1_pushCounterMass f mass y = ∑ x, mass x := by
  unfold cvqcPrivate1_pushCounterMass
  rw [Finset.sum_comm]
  simp

/-- Four tagged probability masses yield a counter transition after erasing the attempt tag. -/
def eraseCounterAttempt {S : Type*} (m : SourceAttempt → S → ℝ) (y : S) : ℝ :=
  m .keep y + m .keepFailure y + m .testLoss y + m .testWin y

/-- Joint probabilities of test/keep and conditional win/failure. -/
def counterAttemptRate (q w p : ℝ) : SourceAttempt → ℝ
  | .keep => q * (1 - p)
  | .keepFailure => q * p
  | .testLoss => (1 - q) * (1 - w)
  | .testWin => (1 - q) * w

/-- Convert a conditional destination law into the joint transition law. -/
def counterAttemptMass {S : Type*} (q w p : ℝ) (dest : SourceAttempt → S → ℝ)
    (a : SourceAttempt) (y : S) : ℝ :=
  counterAttemptRate q w p a * dest a y

/-- Move the removed failure and win mass to their corresponding quiet-keep and
test-loss destinations. Only the indicated outcome is changed. -/
noncomputable def clipCounterAttemptMass {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S) :
    SourceAttempt → S → ℝ
  | .keep => fun y => q * (1 - p) * dest .keep y +
      q * (p - p') * cvqcPrivate1_pushCounterMass noFailure (dest .keepFailure) y
  | .keepFailure => fun y => q * p' * dest .keepFailure y
  | .testLoss => fun y => (1 - q) * (1 - w) * dest .testLoss y +
      (1 - q) * (w - w') * cvqcPrivate1_pushCounterMass noWin (dest .testWin) y
  | .testWin => fun y => (1 - q) * w' * dest .testWin y

private lemma cvqcPrivate1_counterAttemptMass_nonneg {S : Type*} (q w p : ℝ)
    (dest : SourceAttempt → S → ℝ) (hDest : ∀ a y, 0 ≤ dest a y)
    (hq : q ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1) (a : SourceAttempt) (y : S) :
    0 ≤ counterAttemptMass q w p dest a y := by
  cases a <;> simp only [counterAttemptMass, counterAttemptRate] <;>
    apply mul_nonneg _ (hDest _ y) <;>
    exact mul_nonneg (by first | exact hq.1 | exact sub_nonneg.mpr hq.2)
      (by first | exact hw.1 | exact hp.1 | exact sub_nonneg.mpr hw.2 | exact sub_nonneg.mpr hp.2)

private lemma cvqcPrivate1_clipCounterAttemptMass_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hDest : ∀ a y, 0 ≤ dest a y) (hq : q ∈ Set.Icc 0 1)
    (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hw' : w' ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 p) (a : SourceAttempt) (y : S) :
    0 ≤ clipCounterAttemptMass q w p w' p' dest noFailure noWin a y := by
  have hQ : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  cases a with
  | keep =>
    exact add_nonneg (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hp.2)) (hDest _ y))
      (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hp'.2))
        (cvqcPrivate1_pushCounterMass_nonneg _ (hDest .keepFailure) y))
  | keepFailure => exact mul_nonneg (mul_nonneg hq.1 hp'.1) (hDest _ y)
  | testLoss =>
    exact add_nonneg (mul_nonneg (mul_nonneg hQ (sub_nonneg.mpr hw.2)) (hDest _ y))
      (mul_nonneg (mul_nonneg hQ (sub_nonneg.mpr hw'.2))
        (cvqcPrivate1_pushCounterMass_nonneg _ (hDest .testWin) y))
  | testWin => exact mul_nonneg (mul_nonneg hQ hw'.1) (hDest _ y)

private lemma cvqcPrivate1_sum_counterAttemptMass {S : Type*} [Fintype S] (q w p : ℝ)
    (dest : SourceAttempt → S → ℝ) (hNorm : ∀ a, ∑ y, dest a y = 1) (a : SourceAttempt) :
    ∑ y, counterAttemptMass q w p dest a y = counterAttemptRate q w p a := by
  simp only [counterAttemptMass, ← Finset.mul_sum, hNorm, mul_one]

private lemma cvqcPrivate1_sum_clipCounterAttemptMass {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hNorm : ∀ a, ∑ y, dest a y = 1) (a : SourceAttempt) :
    (∑ y, clipCounterAttemptMass q w p w' p' dest noFailure noWin a y) =
      counterAttemptRate q w' p' a := by
  cases a <;>
    simp only [clipCounterAttemptMass, counterAttemptRate, Finset.sum_add_distrib,
      ← Finset.mul_sum, cvqcPrivate1_sum_pushCounterMass, hNorm] <;> ring

private lemma cvqcPrivate1_eraseCounterAttempt_nonneg {S : Type*} {m : SourceAttempt → S → ℝ}
    (h : ∀ a y, 0 ≤ m a y) (y : S) : 0 ≤ eraseCounterAttempt m y := by
  unfold eraseCounterAttempt
  exact add_nonneg (add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)

private lemma cvqcPrivate1_eraseCounterAttempt_norm {S : Type*} [Fintype S] {m : SourceAttempt → S → ℝ}
    (q w p : ℝ) (h : ∀ a, ∑ y, m a y = counterAttemptRate q w p a) :
    ∑ y, eraseCounterAttempt m y = 1 := by
  simp only [eraseCounterAttempt, Finset.sum_add_distrib, h, counterAttemptRate]
  ring

/-- Changing the two rates costs at most the total moved mass. -/
theorem counter_clip_row_tv_le {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hDest : ∀ a y, 0 ≤ dest a y) (hNorm : ∀ a, ∑ y, dest a y = 1)
    (hq : q ∈ Set.Icc 0 1) (hw' : w' ≤ w) (hp' : p' ≤ p) :
    finiteTvDist (eraseCounterAttempt (counterAttemptMass q w p dest))
      (eraseCounterAttempt (clipCounterAttemptMass q w p w' p' dest noFailure noWin)) ≤
      q * (p - p') + (1 - q) * (w - w') := by
  let a := q * (p - p')
  let b := (1 - q) * (w - w')
  let P₀ := dest .keepFailure
  let P₁ := cvqcPrivate1_pushCounterMass noFailure P₀
  let W₀ := dest .testWin
  let W₁ := cvqcPrivate1_pushCounterMass noWin W₀
  have ha : 0 ≤ a := mul_nonneg hq.1 (sub_nonneg.mpr hp')
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hw')
  have hDiff (y : S) : eraseCounterAttempt (counterAttemptMass q w p dest) y -
      eraseCounterAttempt (clipCounterAttemptMass q w p w' p' dest noFailure noWin) y =
      a * (P₀ y - P₁ y) + b * (W₀ y - W₁ y) := by
    simp only [eraseCounterAttempt, counterAttemptMass, counterAttemptRate, clipCounterAttemptMass, a, b,
      P₀, P₁, W₀, W₁]
    ring
  have absDiff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ≤ x + y :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * (∑ y, (a * (P₀ y + P₁ y) + b * (W₀ y + W₁ y))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      rw [hDiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (absDiff (hDest .keepFailure y) (cvqcPrivate1_pushCounterMass_nonneg _ (hDest .keepFailure) y)) ha)
        (mul_le_mul_of_nonneg_left
          (absDiff (hDest .testWin y) (cvqcPrivate1_pushCounterMass_nonneg _ (hDest .testWin) y)) hb)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, P₀, P₁, W₀, W₁, cvqcPrivate1_sum_pushCounterMass, hNorm, a, b]
      ring

/-- Counter values after a given number of attempts. The cap on counted failures is
built into the state space, and the mark bound allows final dummy completion. -/
structure SourceCounters (n K d : ℕ) where
  tests : Fin (n + 1)
  wins : Fin (n + 1)
  keeps : Fin (n + 1)
  marks : Fin (K + 1)
  failures : Fin (d + 1)
  aborted : Bool
  deriving DecidableEq, Fintype

namespace SourceCounters

variable {n K d : ℕ}

/-- The four counters relevant to the moment bound follow their indicated increments.
Marks cannot decrease and the abort bit is absorbing. -/
def Lawful (x : SourceCounters n K d) (a : SourceAttempt) (y : SourceCounters (n + 1) K d) : Prop :=
  y.tests.val = x.tests.val + (match a with | .testLoss | .testWin => 1 | _ => 0) ∧
    y.wins.val = x.wins.val + (match a with | .testWin => 1 | _ => 0) ∧
    y.keeps.val = x.keeps.val + (match a with | .keep | .keepFailure => 1 | _ => 0) ∧
    y.failures.val = x.failures.val + (match a with | .keepFailure => 1 | _ => 0) ∧
    x.marks ≤ y.marks ∧ (x.aborted = true → y.aborted = true)

private def cvqcPrivate1_removeWin (y : SourceCounters n K d) : SourceCounters n K d :=
  { y with wins := ⟨y.wins.val - 1, (Nat.sub_le _ _).trans_lt y.wins.isLt⟩ }

private def cvqcPrivate1_removeFailure (y : SourceCounters n K d) : SourceCounters n K d :=
  { y with failures := ⟨y.failures.val - 1, (Nat.sub_le _ _).trans_lt y.failures.isLt⟩ }

private theorem cvqcPrivate1_lawful_removeWin {x : SourceCounters n K d} {y : SourceCounters (n + 1) K d}
    (h : x.Lawful .testWin y) : x.Lawful .testLoss y.cvqcPrivate1_removeWin := by
  obtain ⟨hTests, hWins, hKeeps, hFailures, hMarks, hAbort⟩ := h
  refine ⟨hTests, ?_, hKeeps, hFailures, hMarks, hAbort⟩
  change y.wins.val - 1 = x.wins.val + 0
  change y.wins.val = x.wins.val + 1 at hWins
  omega

private theorem cvqcPrivate1_lawful_removeFailure {x : SourceCounters n K d} {y : SourceCounters (n + 1) K d}
    (h : x.Lawful .keepFailure y) : x.Lawful .keep y.cvqcPrivate1_removeFailure := by
  obtain ⟨hTests, hWins, hKeeps, hFailures, hMarks, hAbort⟩ := h
  refine ⟨hTests, hWins, hKeeps, ?_, hMarks, hAbort⟩
  change y.failures.val - 1 = x.failures.val + 0
  change y.failures.val = x.failures.val + 1 at hFailures
  omega

private def cvqcPrivate1_quietKeep (x : SourceCounters n K d) : SourceCounters (n + 1) K d :=
  ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩

private def cvqcPrivate1_quietTestLoss (x : SourceCounters n K d) : SourceCounters (n + 1) K d :=
  ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

private theorem cvqcPrivate1_lawful_quietKeep (x : SourceCounters n K d) : x.Lawful .keep x.cvqcPrivate1_quietKeep :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩

private theorem cvqcPrivate1_lawful_quietTestLoss (x : SourceCounters n K d) : x.Lawful .testLoss x.cvqcPrivate1_quietTestLoss :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩

private def cvqcPrivate1_rareAttemptMass (q : ℝ) (x : SourceCounters n K d) :
    SourceAttempt → SourceCounters (n + 1) K d → ℝ
  | .keep => fun y => if y = x.cvqcPrivate1_quietKeep then q else 0
  | .testLoss => fun y => if y = x.cvqcPrivate1_quietTestLoss then 1 - q else 0
  | _ => fun _ => 0

private lemma cvqcPrivate1_rareAttemptMass_nonneg {q : ℝ} (hq : q ∈ Set.Icc 0 1) (x : SourceCounters n K d)
    (a : SourceAttempt) (y : SourceCounters (n + 1) K d) : 0 ≤ x.cvqcPrivate1_rareAttemptMass q a y := by
  cases a <;> simp only [cvqcPrivate1_rareAttemptMass] <;> (try split) <;>
    first | exact hq.1 | exact sub_nonneg.mpr hq.2 | exact le_rfl

private lemma cvqcPrivate1_sum_rareAttemptMass (q : ℝ) (x : SourceCounters n K d) (a : SourceAttempt) :
    ∑ y, x.cvqcPrivate1_rareAttemptMass q a y = counterAttemptRate q 0 0 a := by
  cases a <;> simp [cvqcPrivate1_rareAttemptMass, counterAttemptRate]

private lemma cvqcPrivate1_rareAttemptMass_lawful (q : ℝ) (x : SourceCounters n K d) (a : SourceAttempt)
    (y : SourceCounters (n + 1) K d) (h : x.cvqcPrivate1_rareAttemptMass q a y ≠ 0) : x.Lawful a y := by
  cases a with
  | keep =>
    have hy : y = x.cvqcPrivate1_quietKeep := by
      by_contra hy
      exact h (if_neg hy)
    exact hy ▸ x.cvqcPrivate1_lawful_quietKeep
  | testLoss =>
    have hy : y = x.cvqcPrivate1_quietTestLoss := by
      by_contra hy
      exact h (if_neg hy)
    exact hy ▸ x.cvqcPrivate1_lawful_quietTestLoss
  | keepFailure => exact (h rfl).elim
  | testWin => exact (h rfl).elim

/-- A nonzero pushed mass comes from some nonzero original mass with that destination. -/
private lemma cvqcPrivate1_pushCounterMass_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    {f : S → S} {mass : S → ℝ} {y : S} (h : cvqcPrivate1_pushCounterMass f mass y ≠ 0) :
    ∃ x, f x = y ∧ mass x ≠ 0 := by
  classical
  by_contra hNone
  apply h
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with hx
  · by_contra hx'
    exact hNone ⟨x, hx, hx'⟩
  · rfl

private lemma cvqcPrivate1_mul_ne_zero_of_scaled_ne_zero {a p p' m : ℝ} (hp' : 0 ≤ p' ∧ p' ≤ p)
    (h : a * p' * m ≠ 0) : a * p * m ≠ 0 := by
  have hpPos : 0 < p := (lt_of_le_of_ne hp'.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h)).symm).trans_le hp'.2
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)) hpPos.ne')
    (right_ne_zero_of_mul h)

private lemma cvqcPrivate1_mul_ne_zero_of_removed_ne_zero {a p p' m₀ m : ℝ} (hp' : 0 ≤ p' ∧ p' ≤ p)
    (h : a * (p - p') * m₀ ≠ 0) (hm : m ≠ 0) : a * p * m ≠ 0 := by
  have hSub : p - p' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hp : 0 < p := by
    have hPos : 0 < p - p' := lt_of_le_of_ne (sub_nonneg.mpr hp'.2) hSub.symm
    linarith [hp'.1]
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)) hp.ne') hm

private lemma cvqcPrivate1_clip_lawful (x : SourceCounters n K d)
    (q w p w' p' : ℝ) (dest : SourceAttempt → SourceCounters (n + 1) K d → ℝ)
    (hw' : w' ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 p)
    (hLaw : ∀ a y, counterAttemptMass q w p dest a y ≠ 0 → x.Lawful a y)
    (a : SourceAttempt) (y : SourceCounters (n + 1) K d)
    (h : clipCounterAttemptMass q w p w' p' dest cvqcPrivate1_removeFailure cvqcPrivate1_removeWin a y ≠ 0) :
    x.Lawful a y := by
  cases a with
  | keep =>
    by_cases hKeep : counterAttemptMass q w p dest .keep y = 0
    · simp only [counterAttemptMass, counterAttemptRate] at hKeep
      simp only [clipCounterAttemptMass, hKeep, zero_add] at h
      obtain ⟨z, rfl, hz⟩ := cvqcPrivate1_pushCounterMass_ne_zero (right_ne_zero_of_mul h)
      exact cvqcPrivate1_lawful_removeFailure (hLaw .keepFailure z (cvqcPrivate1_mul_ne_zero_of_removed_ne_zero hp' h hz))
    · exact hLaw .keep y hKeep
  | keepFailure =>
    exact hLaw .keepFailure y (cvqcPrivate1_mul_ne_zero_of_scaled_ne_zero hp' h)
  | testLoss =>
    by_cases hLoss : counterAttemptMass q w p dest .testLoss y = 0
    · simp only [counterAttemptMass, counterAttemptRate] at hLoss
      simp only [clipCounterAttemptMass, hLoss, zero_add] at h
      obtain ⟨z, rfl, hz⟩ := cvqcPrivate1_pushCounterMass_ne_zero (right_ne_zero_of_mul h)
      exact cvqcPrivate1_lawful_removeWin (hLaw .testWin z (cvqcPrivate1_mul_ne_zero_of_removed_ne_zero hw' h hz))
    · exact hLaw .testLoss y hLoss
  | testWin =>
    exact hLaw .testWin y (cvqcPrivate1_mul_ne_zero_of_scaled_ne_zero hw' h)

end SourceCounters

/-- The original one-time counter marginals are propagated by the current-counter conditional
transition laws. Rates are the conditional win and failure probabilities within their branches. -/
def sourceCounterKernel {K d : ℕ} (q : ℝ)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) : SourceCounters (i + 1) K d → ℝ :=
  eraseCounterAttempt (counterAttemptMass q (w i x) (p i x) (dest i x))

/-- Exact-drift comparison for the finite counter process of Section 12. Conditional destination
laws describe each of the four outcomes. At common states the comparison downgrades removed wins
and failures and keeps the other recorded counters. At rare states it makes a quiet keep or
a test loss. Total variation is charged against the original one-time marginals. -/
theorem sourceCounterComparison {K d : ℕ} (N R : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω r C₀ ε γ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hDest : ∀ i x a y, 0 ≤ dest i x a y) (hDestNorm : ∀ i x a, ∑ y, dest i x a y = 1)
    (hLawful : ∀ i x a y,
      counterAttemptMass q (w i x) (p i x) (dest i x) a y ≠ 0 → x.Lawful a y)
    (hEvents : ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ R)
    (hApprox : ∀ i < N, ∀ x, γ ≤ runFiniteKernels μ (sourceCounterKernel q w p dest) i x →
      w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε) :
    ∃ (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
      (w' p' : (i : ℕ) → SourceCounters i K d → ℝ),
      (∀ i x a y, 0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y)) ∧
      (∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w' i x) (p' i x) a) ∧
      (∀ i x, w' i x ∈ Set.Icc 0 ω ∧ p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        p' i x ≤ 1) ∧
      finiteTvDist (runFiniteKernels μ (sourceCounterKernel q w p dest) N)
        (runFiniteKernels μ (fun i x => eraseCounterAttempt (J i x)) N) ≤ R * γ + 2 * N * ε := by
  classical
  let Original := sourceCounterKernel q w p dest
  let rare (i : ℕ) : Finset (SourceCounters i K d) := if i < N then
    Finset.univ.filter (fun x => runFiniteKernels μ Original i x < γ) else Finset.univ
  let w' (i : ℕ) (x : SourceCounters i K d) := if x ∈ rare i then 0 else clippedWin ω (w i x)
  let p' (i : ℕ) (x : SourceCounters i K d) := if x ∈ rare i then 0 else clippedFailure r ε (p i x)
  let J (i : ℕ) (x : SourceCounters i K d) :=
    if x ∈ rare i then x.cvqcPrivate1_rareAttemptMass q else
      clipCounterAttemptMass q (w i x) (p i x) (w' i x) (p' i x) (dest i x)
        SourceCounters.cvqcPrivate1_removeFailure SourceCounters.cvqcPrivate1_removeWin
  let Compare (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  have hClipped (i : ℕ) (x : SourceCounters i K d) (hx : x ∉ rare i) :
      (w' i x ∈ Set.Icc 0 ω ∧ 0 ≤ w i x - w' i x ∧ w i x - w' i x ≤ ε) ∧
      (p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        0 ≤ p i x - p' i x ∧ p i x - p' i x ≤ r * ε) := by
    have hi : i < N := by
      by_contra hi
      exact hx (by simp [rare, hi])
    have hCommon : γ ≤ runFiniteKernels μ Original i x := by
      apply le_of_not_gt
      intro hLt
      exact hx (by simp [rare, hi, hLt])
    have hh := hApprox i hi x hCommon
    simpa only [w', p', if_neg hx] using
      counter_clip_rates ω (w i x) (p i x) r C₀ ε hω (hw i x) (hp i x) hr hC hε hh.1 hh.2
  have hProperties (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
      (y : SourceCounters (i + 1) K d) :
      0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y) := by
    by_cases hx : x ∈ rare i
    · simp only [J, if_pos hx]
      exact ⟨SourceCounters.cvqcPrivate1_rareAttemptMass_nonneg hq x a y,
        SourceCounters.cvqcPrivate1_rareAttemptMass_lawful q x a y⟩
    · simp only [J, if_neg hx]
      obtain ⟨⟨hw', hwUp, _⟩, ⟨hp', hpUp, _⟩⟩ := hClipped i x hx
      have hW : w' i x ∈ Set.Icc 0 (w i x) := ⟨hw'.1, sub_nonneg.mp hwUp⟩
      have hP : p' i x ∈ Set.Icc 0 (p i x) := ⟨hp'.1, sub_nonneg.mp hpUp⟩
      exact ⟨cvqcPrivate1_clipCounterAttemptMass_nonneg _ _ _ _ _ _ _ _ (hDest i x) hq (hw i x)
        (hp i x) hW hP a y, SourceCounters.cvqcPrivate1_clip_lawful x _ _ _ _ _ _ hW hP (hLawful i x) a y⟩
  have hJoint (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
      ∑ y, J i x a y = counterAttemptRate q (w' i x) (p' i x) a := by
    by_cases hx : x ∈ rare i
    · simpa only [J, w', p', if_pos hx] using SourceCounters.cvqcPrivate1_sum_rareAttemptMass q x a
    · simp only [J, if_neg hx]
      exact cvqcPrivate1_sum_clipCounterAttemptMass _ _ _ _ _ _ _ _ (hDestNorm i x) a
  have hRates (i : ℕ) (x : SourceCounters i K d) :
      w' i x ∈ Set.Icc 0 ω ∧ p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        p' i x ≤ 1 := by
    by_cases hx : x ∈ rare i
    · simp only [w', p', if_pos hx, sub_zero]
      exact ⟨⟨le_rfl, hω.1⟩, ⟨le_rfl, mul_nonneg (mul_nonneg hr.1 hC) hω.1⟩, zero_le_one⟩
    · have h := hClipped i x hx
      exact ⟨h.1.1, h.2.1, (sub_nonneg.mp h.2.2.1).trans (hp i x).2⟩
  refine ⟨J, w', p', hProperties, hJoint, hRates, ?_⟩
  have hOriginalPos (i : ℕ) (x : SourceCounters i K d) (y : SourceCounters (i + 1) K d) :
      0 ≤ Original i x y :=
    cvqcPrivate1_eraseCounterAttempt_nonneg (fun a z =>
      cvqcPrivate1_counterAttemptMass_nonneg _ _ _ _ (hDest i x) hq (hw i x) (hp i x) a z) y
  have hOriginalNorm (i : ℕ) (x : SourceCounters i K d) : ∑ y, Original i x y = 1 :=
    cvqcPrivate1_eraseCounterAttempt_norm _ _ _ (fun a => cvqcPrivate1_sum_counterAttemptMass _ _ _ _ (hDestNorm i x) a)
  have hComparePos (i : ℕ) (x : SourceCounters i K d) (y : SourceCounters (i + 1) K d) :
      0 ≤ Compare i x y := cvqcPrivate1_eraseCounterAttempt_nonneg (fun a z => (hProperties i x a z).1) y
  have hCompareNorm (i : ℕ) (x : SourceCounters i K d) : ∑ y, Compare i x y = 1 :=
    cvqcPrivate1_eraseCounterAttempt_norm q (w' i x) (p' i x) (hJoint i x)
  have hCommonTV (i : ℕ) (x : SourceCounters i K d) (hx : x ∉ rare i) :
      finiteTvDist (Original i x) (Compare i x) ≤ 2 * ε := by
    obtain ⟨⟨_, hW, hWε⟩, ⟨_, hP, hPε⟩⟩ := hClipped i x hx
    simp only [Original, Compare, sourceCounterKernel, J, if_neg hx]
    refine (counter_clip_row_tv_le _ _ _ _ _ _ _ _ (hDest i x) (hDestNorm i x)
      hq (sub_nonneg.mp hW) (sub_nonneg.mp hP)).trans ?_
    have hPε' := hPε.trans (mul_le_of_le_one_left hε hr.2)
    calc
      _ ≤ q * ε + (1 - q) * ε := add_le_add (mul_le_mul_of_nonneg_left hPε' hq.1)
        (mul_le_mul_of_nonneg_left hWε (sub_nonneg.mpr hq.2))
      _ ≤ _ := by linarith
  have hTerminal := finiteTvDist_rare_transition_run_le μ Original Compare hμ hμNorm hOriginalPos
    hOriginalNorm hComparePos hCompareNorm rare (fun _ => 2 * ε) (fun _ => by positivity)
    hCommonTV N
  have hRareMass : (∑ i ∈ Finset.range N, ∑ x ∈ rare i, runFiniteKernels μ Original i x) ≤ R * γ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (Fintype.card (SourceCounters i K d) : ℝ) * γ := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ _x ∈ rare i, γ := by
            apply Finset.sum_le_sum
            intro x hx
            exact (by simpa only [rare, if_pos (Finset.mem_range.mp hi), Finset.mem_filter,
              Finset.mem_univ, true_and] using hx : runFiniteKernels μ Original i x < γ).le
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (rare i)) hγ
      _ = (↑(∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d)) : ℝ) * γ := by
        rw [← Finset.sum_mul]
        norm_cast
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hEvents) hγ
  refine hTerminal.trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith only [hRareMass]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptivePlacement


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical

noncomputable section

/-- Place a whole native continuation on ordered wires of a persistent
larger prover core. The untouched coordinates stay available as spectators. -/
abbrev remapProver {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) : Prover :=
  ⟨m, P.steps.map (remapStep e)⟩

private theorem cvqcPrivate2_project_word {n : ℕ} (w : List (Fin n)) (a : Qubits w.length) (ψ : QState n) (x : Qubits n) :
    project w a ψ x = if w.map x = List.ofFn a then ψ x else 0 := by
  have hWord : List.ofFn (x ∘ w.get) = w.map x := by
    rw [← List.map_ofFn, show List.ofFn w.get = w from List.ofFn_getElem]
  rw [← hWord]
  unfold project
  apply if_congr _ rfl rfl
  exact ⟨fun h => congrArg List.ofFn (funext h), fun h i => congrFun (List.ofFn_injective h) i⟩

private theorem cvqcPrivate2_split_replace {n m : ℕ} (e : Fin n ↪ Fin m)
    (x : Qubits m) (u : Qubits n) :
    wireSubsetBasisEquiv e (Steane.replaceBits e x u) = (u, (wireSubsetBasisEquiv e x).2) := by
  apply Prod.ext
  · funext i
    exact Steane.replaceBits_inside _ _ _ _
  · funext i
    exact Steane.replaceBits_outside _ _ _ _ i.property

def outcomeRemap {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n) :
    Qubits step.outW.length ≃ Qubits (remapStep e step).outW.length :=
  Equiv.arrowCongr (finCongr (List.length_map (f := e)).symm) (Equiv.refl Bool)

theorem outcomeRemap_word {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n)
    (a : Qubits step.outW.length) :
    List.ofFn (outcomeRemap e step a) = List.ofFn a := by
  have h : step.outW.length = (remapStep e step).outW.length := (List.length_map (f := e)).symm
  exact (List.ofFn_congr h a).symm

theorem remap_reply_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n)
    (message : Str) (a : Qubits step.outW.length) (ψ : QState m)
    (s : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    let moved := remapStep e step
    (fun u => project moved.outW (outcomeRemap e step a)
      (runLayered moved.circ (loadX moved.inW (padEnc message) ψ)) (split.symm (u, s))) =
      project step.outW a
        (runLayered step.circ (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s))))) := by
  let split := wireSubsetBasisEquiv e
  let moved := remapStep e step
  funext u
  let x := split.symm (u, s)
  have hData : x ∘ e = u := congrArg Prod.fst (split.apply_symm_apply (u, s))
  have hRead : moved.outW.map x = step.outW.map u := by
    change (step.outW.map e).map x = _
    rw [List.map_map, hData]
  have hReplace (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    exact (cvqcPrivate2_split_replace e x v).trans (congrArg (fun p => (v, p.2)) (split.apply_symm_apply (u, s)))
  have hRun : runLayered moved.circ (loadX moved.inW (padEnc message) ψ) x =
      runLayered step.circ (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s)))) u := by
    dsimp only [moved, remapStep]
    rw [singletonLayers_run, Steane.runEmbedded_apply, hData, loadX_embedded]
    simp only [hReplace]
  change project moved.outW (outcomeRemap e step a) (runLayered moved.circ
      (loadX moved.inW (padEnc message) ψ)) x = _
  rw [cvqcPrivate2_project_word, cvqcPrivate2_project_word, hRead, outcomeRemap_word, hRun]

private theorem cvqcPrivate2_fixed_runFrom_succ (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ))) := by
  let R :=
    match P.steps[i]? with
      | none => runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, R) = R
  simp

/-- The actual adaptive continuation on remapped wires is the sum of
its runs on the original data fibers. Every literal message and report
is preserved through the embedding. -/
theorem runFrom_remapProver (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    runFrom (party next accept) (remapProver P e) (some [true]) i k tr ψ =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s))) := by
  let split := wireSubsetBasisEquiv e
  dsimp only
  induction k generalizing i tr ψ with
  | zero =>
    simp only [runFrom]
    rw [← Finset.sum_mul]
    congr 1
    rw [← split.symm.sum_comp (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  | succ k ih =>
    rw [cvqcPrivate2_fixed_runFrom_succ]
    simp_rw [cvqcPrivate2_fixed_runFrom_succ P next accept i k]
    have hs : (remapProver P e).steps[i]? = P.steps[i]?.map (remapStep e) := List.getElem?_map
    rw [hs]
    cases hstep : P.steps[i]? with
    | none => exact ih _ _ _
    | some step =>
      let moved := remapStep e step
      let lift := outcomeRemap e step
      let message := next tr
      let A := party next accept
      let Q := remapProver P e
      let big := runLayered moved.circ (loadX moved.inW (padEnc message) ψ)
      change (∑ a : Qubits moved.outW.length,
        runFrom A Q (some [true]) (i + 1) k (tr ++ [(message, List.ofFn a)]) (project moved.outW a big)) = _
      rw [← lift.sum_comp (fun a => runFrom A Q (some [true]) (i + 1) k (tr ++ [(message, List.ofFn a)])
        (project moved.outW a big))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have hWord : List.ofFn (lift a) = List.ofFn a := outcomeRemap_word e step a
      rw [hWord, ih]
      apply Finset.sum_congr rfl
      intro s _
      have hFiber :
          (fun u => project moved.outW (lift a) big (split.symm (u, s))) =
            project step.outW a (runLayered step.circ
              (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s))))) :=
        remap_reply_fiber e step message a ψ s
      rw [hFiber]

/-- The continuation starts just after the given protocol prefix, keeping
the original transcript and incoming projected state. -/
theorem runFrom_after_prefix (P : Prover) (front : List (RoundStep P.n))
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) ⟨P.n, front ++ P.steps⟩ (some [true]) (front.length + i) k tr ψ =
      runFrom (party next accept) P (some [true]) i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    rw [cvqcPrivate2_fixed_runFrom_succ, cvqcPrivate2_fixed_runFrom_succ]
    have hStep : (⟨P.n, front ++ P.steps⟩ : Prover).steps[front.length + i]? = P.steps[i]? := by
      change (front ++ P.steps)[front.length + i]? = _
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    rw [hStep]
    cases P.steps[i]? with
    | none =>
      rw [show front.length + i + 1 = front.length + (i + 1) by omega]
      exact ih _ _ _
    | some step =>
      apply Finset.sum_congr rfl
      intro a _
      rw [show front.length + i + 1 = front.length + (i + 1) by omega]
      exact ih _ _ _

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical

noncomputable section

/-- The physical report is used as a literal list. A word with a wrong
length projects to zero because no basis assignment reports that word. -/
def rawResponse {n : ℕ} (s : Option (RoundStep n)) (msg raw : Str) (ψ : QState n) : QState n :=
  match s with
  | none => ψ
  | some step => fun x =>
    if step.outW.map x = raw then runLayered step.circ (loadX step.inW (padEnc msg) ψ) x else 0

theorem rawResponse_reply {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) (ψ : QState n) :
    rawResponse s msg (reply s a) ψ = response s msg ψ a := by
  cases s with
  | none => rfl
  | some step =>
    funext x
    have h : List.ofFn (x ∘ step.outW.get) = step.outW.map x := by
      rw [← List.map_ofFn, show List.ofFn step.outW.get = step.outW from List.ofFn_getElem]
    change Qubits step.outW.length at a
    simp only [rawResponse,reply,response,project]
    rw [← h]
    apply if_congr _ rfl rfl
    exact ⟨fun h i => congrFun (List.ofFn_injective h) i,fun h => congrArg List.ofFn (funext h)⟩

/-- The literal step and the complete classical message and reply on
one report path, before any later verifier processing. -/
abbrev RoundRecord (n : ℕ) := Option (RoundStep n) × (Str × Str)

def replayRecord {n : ℕ} (ψ : QState n) (record : RoundRecord n) : QState n :=
  rawResponse record.1 record.2.1 record.2.2 ψ

def adaptiveRecords (P : Prover) (next : Transcript → Str) :
    (i k : ℕ) → Path P i k → Transcript → List (RoundRecord P.n)
  | _, 0, _, _ => []
  | i, k+1, (a,tail), tr =>
    let round := P.steps[i]?
    let word := (next tr,reply round a)
    (round,word) :: adaptiveRecords P next (i+1) k tail (tr++[word])

/-- The recorded path determines the projected vector by a literal native
operator fold, even when future messages depend on the exact raw reports. -/
theorem adaptivePath_eq_replay (P : Prover) (next : Transcript → Str) (i k : ℕ) (a : Path P i k)
    (tr : Transcript) (ψ : QState P.n) :
    let records := adaptiveRecords P next i k a tr
    adaptivePath P next i k a tr ψ = (tr ++ records.map Prod.snd, records.foldl replayRecord ψ) := by
  induction k generalizing i tr ψ with
  | zero => simp [adaptivePath,adaptiveRecords]
  | succ k ih =>
    rcases a with ⟨a,tail⟩
    simp only [adaptivePath,adaptiveRecords,List.map_cons,List.foldl_cons,replayRecord,rawResponse_reply]
    rw [ih]
    simp only [List.append_assoc,List.singleton_append]

/-- Remapping the native step preserves each spectator fiber's raw
branch, so independent copies remain factored on every report path. -/
theorem rawResponse_remap_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) (rest : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    (fun u => rawResponse (some (remapStep e s)) msg raw ψ (split.symm (u,rest))) =
      rawResponse (some s) msg raw (fun u => ψ (split.symm (u,rest))) := by
  dsimp only
  by_cases h : raw.length = s.outW.length
  · let a : Qubits s.outW.length := fun j => raw.get ⟨j.val,by rw [h]; exact j.isLt⟩
    have hA : List.ofFn a = raw := by
      apply List.ext_getElem
      · simp [h]
      · intro i h₁ h₂
        simp only [List.getElem_ofFn, a, List.get_eq_getElem]
    let b : Outcome (some (remapStep e s)) := outcomeRemap e s a
    let base : Outcome (some s) := a
    have hWord : reply (some (remapStep e s)) b = raw :=
      (outcomeRemap_word e s a).trans hA
    have hMoved := rawResponse_reply (some (remapStep e s)) msg b ψ
    have hBase := rawResponse_reply (some s) msg base (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,rest)))
    rw [hWord] at hMoved
    rw [show reply (some s) base = raw from hA] at hBase
    rw [hMoved,hBase]
    exact remap_reply_fiber e s msg a ψ rest
  · funext u
    have hBase (x : Qubits n) : s.outW.map x ≠ raw := fun he => h (by simpa only [List.length_map] using (congrArg List.length he).symm)
    have hMoved (x : Qubits m) : (remapStep e s).outW.map x ≠ raw := fun he => h (by
      simpa only [remapStep,List.length_map] using (congrArg List.length he).symm)
    simp only [rawResponse,if_neg (hBase _),if_neg (hMoved _)]

/-- Put the recorded native step on its original physical copy bank,
preserving the message and raw report fields. -/
def remapRecord {n m : ℕ} (e : Fin n ↪ Fin m) (record : RoundRecord n) : RoundRecord m :=
  (record.1.map (remapStep e),record.2)

theorem rawResponse_smul {n : ℕ} (s : Option (RoundStep n)) (msg raw : Str)
    (c : ℂ) (ψ : QState n) : rawResponse s msg raw (c • ψ) = c • rawResponse s msg raw ψ := by
  cases s with
  | none => rfl
  | some step =>
    funext x
    have h : loadX step.inW (padEnc msg) (c • ψ) = c • loadX step.inW (padEnc msg) ψ := rfl
    simp only [rawResponse,h,← nativeCircuitLinear_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    split <;> simp

private theorem cvqcPrivate3_replayRecord_smul {n : ℕ} (c : ℂ) (ψ : QState n) (record : RoundRecord n) :
    replayRecord (c • ψ) record = c • replayRecord ψ record :=
  rawResponse_smul record.1 record.2.1 record.2.2 c ψ

theorem replayRecords_smul {n : ℕ} (c : ℂ) (ψ : QState n) (records : List (RoundRecord n)) :
    records.foldl replayRecord (c • ψ) = c • records.foldl replayRecord ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons record tail ih => simp only [List.foldl_cons,cvqcPrivate3_replayRecord_smul,ih]

/-- An entire contiguous recorded copy schedule acts independently in
each complementary basis fiber, with its literal adaptive reports fixed. -/
theorem replayRecords_remap_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (records : List (RoundRecord n))
    (ψ : QState m) (rest : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    (fun u => (records.map (remapRecord e)).foldl replayRecord ψ (split.symm (u,rest))) =
      records.foldl replayRecord (fun u => ψ (split.symm (u,rest))) := by
  induction records generalizing ψ with
  | nil => rfl
  | cons record tail ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    obtain ⟨s,msg,raw⟩ := record
    cases s with
    | none => rfl
    | some step =>
      exact congrArg (fun u => tail.foldl replayRecord u) (rawResponse_remap_fiber e step msg raw ψ rest)

/-- Product across disjoint copy banks is maintained on each full report
branch, allowing earlier real-copy outputs to be entangled within their
own untouched banks. -/
theorem replayRecords_remap_product {n m : ℕ} (e : Fin n ↪ Fin m) (records : List (RoundRecord n))
    (ψ : QState m) (base : QState n) (other : ({i : Fin m // i ∉ Set.range e} → Bool) → ℂ)
    (hProd : ∀ u rest, ψ ((wireSubsetBasisEquiv e).symm (u,rest)) = other rest * base u) :
    ∀ u rest, (records.map (remapRecord e)).foldl replayRecord ψ ((wireSubsetBasisEquiv e).symm (u,rest)) =
      other rest * records.foldl replayRecord base u := by
  intro u rest
  have h := replayRecords_remap_fiber e records ψ rest
  have hFiber : (fun v => ψ ((wireSubsetBasisEquiv e).symm (v,rest))) = other rest • base :=
    funext fun v => hProd v rest
  dsimp only at h
  rw [hFiber,replayRecords_smul] at h
  exact congrFun h u

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveCopyProduct


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {N : ℕ} {w : I → ℕ}

/-- Each copy has a persistent ordered bank that can become entangled
internally while remaining factored from the other copies. -/
def copyProduct (bank : ∀ i, Fin (w i) ↪ Fin N) (v : ∀ i, QState (w i))
    (passive : QState N) : QState N :=
  fun x => passive x * ∏ i, v i (x ∘ bank i)

private theorem cvqcPrivate4_fiber_read {n : ℕ} (e : Fin n ↪ Fin N) (u : Qubits n)
    (rest : {i : Fin N // i ∉ Set.range e} → Bool) :
    (wireSubsetBasisEquiv e).symm (u,rest) ∘ e = u :=
  congrArg Prod.fst ((wireSubsetBasisEquiv e).apply_symm_apply (u,rest))

private theorem cvqcPrivate4_fiber_other {n : ℕ} (e : Fin n ↪ Fin N) (u v : Qubits n)
    (rest : {i : Fin N // i ∉ Set.range e} → Bool) (q : Fin N) (hq : q ∉ Set.range e) :
    (wireSubsetBasisEquiv e).symm (u,rest) q = (wireSubsetBasisEquiv e).symm (v,rest) q := by
  let j : {i : Fin N // i ∉ Set.range e} := ⟨q,hq⟩
  have read (p : Qubits n) : (wireSubsetBasisEquiv e).symm (p,rest) q = rest j :=
    congrFun (congrArg Prod.snd ((wireSubsetBasisEquiv e).apply_symm_apply (p,rest))) j
  exact (read u).trans (read v).symm

theorem copyProduct_zero {bank : ∀ i, Fin (w i) ↪ Fin N} {v : ∀ i, QState (w i)}
    {passive : QState N} (i : I) (h : v i = 0) : copyProduct bank v passive = 0 := by
  funext x
  change passive x * (∏ j, v j (x ∘ bank j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h _), mul_zero]

/-- A complete contiguous record on one bank updates exactly that copy's
local state. The passive bank and all the other copy vectors are held
in the same computational-basis fibers. -/
theorem replay_copyProduct (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (i : I) (records : List (RoundRecord (w i))) :
    (records.map (remapRecord (bank i))).foldl replayRecord (copyProduct bank v passive) =
      copyProduct bank (Function.update v i (records.foldl replayRecord (v i))) passive := by
  let e := bank i
  let split := wireSubsetBasisEquiv e
  let restOf (a : ∀ j, QState (w j)) (s : {i : Fin N // i ∉ Set.range e} → Bool) : ℂ :=
    let x := split.symm (fun _ => false,s)
    passive x * ∏ j ∈ (Finset.univ : Finset I).erase i, a j (x ∘ bank j)
  have hFactor (a : ∀ j, QState (w j)) (x : Qubits (w i)) (s : {i : Fin N // i ∉ Set.range e} → Bool) :
      copyProduct bank a passive (split.symm (x,s)) = restOf a s * a i x := by
    let y := split.symm (x,s)
    let z := split.symm (fun _ => false,s)
    have hOff (q : Fin N) (hq : q ∉ Set.range e) : y q = z q :=
      cvqcPrivate4_fiber_other e x (fun _ => false) s q hq
    have hRead (j : I) (hj : j ≠ i) : y ∘ bank j = z ∘ bank j := by
      funext q
      apply hOff
      intro hx
      obtain ⟨p,he⟩ := hx
      exact hSep i j hj.symm p q he
    change passive y * (∏ j, a j (y ∘ bank j)) = restOf a s * a i x
    rw [hPassive i y z hOff, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hHere : y ∘ bank i = x := cvqcPrivate4_fiber_read e x s
    rw [hHere]
    have hProd : (∏ j ∈ (Finset.univ : Finset I).erase i, a j (y ∘ bank j)) =
        ∏ j ∈ (Finset.univ : Finset I).erase i, a j (z ∘ bank j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hRead j (Finset.mem_erase.mp hj).1]
    rw [hProd]
    change _ = (passive z * (∏ j ∈ (Finset.univ : Finset I).erase i, a j (z ∘ bank j))) * a i x
    rw [mul_assoc]
  let new := Function.update v i (records.foldl replayRecord (v i))
  have hRest (s : {i : Fin N // i ∉ Set.range e} → Bool) : restOf new s = restOf v s := by
    dsimp only [restOf]
    apply congrArg (fun z => passive (split.symm (fun _ => false,s)) * z)
    apply Finset.prod_congr rfl
    intro j hj
    rw [show new j = v j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  funext y
  let x := (split y).1
  let s := (split y).2
  have hy : split.symm (x,s) = y := split.symm_apply_apply y
  rw [← hy]
  calc
    _ = restOf v s * records.foldl replayRecord (v i) x :=
      replayRecords_remap_product e records (copyProduct bank v passive) (v i) (restOf v) (hFactor v) x s
    _ = _ := by
      rw [hFactor new x s,hRest,show new i = records.foldl replayRecord (v i) from Function.update_self _ _ _]

abbrev CopyRecords (w : I → ℕ) := (i : I) × List (RoundRecord (w i))

def placedRecords (bank : ∀ i, Fin (w i) ↪ Fin N) (schedule : List (CopyRecords w)) : List (RoundRecord N) :=
  schedule.flatMap fun r => r.2.map (remapRecord (bank r.1))

def localRecords (v : ∀ i, QState (w i)) (schedule : List (CopyRecords w)) : ∀ i, QState (w i) :=
  schedule.foldl (fun state r => Function.update state r.1 (r.2.foldl replayRecord (state r.1))) v

/-- The actual full record fold factors into the ordered bank records.
The schedule may visit one copy again after others, as happens when
all edge sweeps precede the terminal downgrade phase. -/
theorem replay_copyProducts (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (schedule : List (CopyRecords w)) :
    (placedRecords bank schedule).foldl replayRecord (copyProduct bank v passive) =
      copyProduct bank (localRecords v schedule) passive := by
  induction schedule generalizing v with
  | nil => rfl
  | cons r tail ih =>
    simp only [placedRecords, List.flatMap_cons, List.foldl_append, localRecords, List.foldl_cons]
    rw [replay_copyProduct bank hSep v passive hPassive r.1 r.2]
    exact ih _

/-- Apply the bank factorization to an adaptive run after reading its
literal scheduled records, before any selected output is revealed. -/
theorem adaptivePath_copyProducts (P : Prover) (next : Transcript → Str) (i k : ℕ) (a : Path P i k)
    (tr : Transcript) (bank : ∀ i, Fin (w i) ↪ Fin P.n)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState P.n)
    (hPassive : ∀ i (x y : Qubits P.n), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (schedule : List (CopyRecords w)) (hRecords : adaptiveRecords P next i k a tr = placedRecords bank schedule) :
    (adaptivePath P next i k a tr (copyProduct bank v passive)).2 = copyProduct bank (localRecords v schedule) passive := by
  have h := congrArg Prod.snd (adaptivePath_eq_replay P next i k a tr (copyProduct bank v passive))
  dsimp only at h
  rw [h,hRecords]
  exact replay_copyProducts bank hSep v passive hPassive schedule

def copyWires (bank : ∀ i, Fin (w i) ↪ Fin N) : Finset (Fin N) :=
  Finset.univ.biUnion (fun i : I => Finset.univ.map (bank i))

def unusedProduct (bank : ∀ i, Fin (w i) ↪ Fin N) (ket : Fin N → Bool → ℂ) : QState N :=
  fun x => ∏ q ∈ Finset.univ \ copyWires bank, ket q (x q)

theorem unusedProduct_independent (bank : ∀ i, Fin (w i) ↪ Fin N) (ket : Fin N → Bool → ℂ)
    (i : I) (x y : Qubits N) (h : ∀ q, q ∉ Set.range (bank i) → x q = y q) :
    unusedProduct bank ket x = unusedProduct bank ket y := by
  unfold unusedProduct
  apply Finset.prod_congr rfl
  intro q hq
  apply congrArg (ket q)
  apply h q
  rintro ⟨j,rfl⟩
  apply (Finset.mem_sdiff.mp hq).2
  unfold copyWires
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩

/-- An initial product of qubit preparations splits into the real and
trap copy vectors on the checked disjoint physical banks. -/
theorem preparation_split (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (ket : Fin N → Bool → ℂ) :
    (fun x : Qubits N => ∏ q, ket q (x q)) =
      copyProduct bank (fun i x => ∏ j : Fin (w i), ket (bank i j) (x j)) (unusedProduct bank ket) := by
  funext x
  let S : I → Finset (Fin N) := fun i => Finset.univ.map (bank i)
  have hSep' : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro q hi hj
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hj
    exact hSep i j hij a b (ha.trans hb.symm)
  have hProduct : (∏ q ∈ copyWires bank, ket q (x q)) =
      ∏ i : I, ∏ j : Fin (w i), ket (bank i j) (x (bank i j)) := by
    change (∏ q ∈ Finset.univ.biUnion S, ket q (x q)) = _
    rw [Finset.prod_biUnion hSep']
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.prod_map _ _ _
  have h := Finset.prod_sdiff (Finset.subset_univ (copyWires bank)) (f := fun q => ket q (x q))
  change _ = (∏ q ∈ Finset.univ \ copyWires bank, ket q (x q)) *
    ∏ i : I, ∏ j : Fin (w i), ket (bank i j) (x (bank i j))
  rw [← hProduct]
  exact h.symm

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProjectedTwirlKraus


set_option autoImplicit false

namespace QAlgorithms

open scoped Matrix

/-- A fixed reference instrument, then a random unitary, then an orthogonal
outcome projection. The unitary coins and reference record remain incoherent. -/
def projectedTwirlOperator {A B V C R : Type*} [Fintype B]
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (v : V) (p : C × R) : Matrix B A ℂ :=
  c • (P v * (U p.1 * K p.2))

variable {A B V C R : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype C] [Fintype R]
  [DecidableEq A] [DecidableEq B]

private theorem cvqcPrivate5_sum_projectedTwirlOperator_gram
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (hP₂ : ∀ v, P v * P v = P v)
    (hTotal : ∑ v, P v = 1) (hU : ∀ j, (U j)ᴴ * U j = 1) (p : C × R) :
    (∑ v, (projectedTwirlOperator c P U K v p)ᴴ * projectedTwirlOperator c P U K v p) =
      (star c * c) • ((K p.2)ᴴ * K p.2) := by
  let T := U p.1 * K p.2
  have hTerm (v : V) : (projectedTwirlOperator c P U K v p)ᴴ * projectedTwirlOperator c P U K v p =
      (star c * c) • (Tᴴ * P v * T) := by
    change (c • (P v * T))ᴴ * (c • (P v * T)) = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc _ (P v), ← Matrix.mul_assoc (P v) (P v), hP₂, ← Matrix.mul_assoc]
  simp only [hTerm, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hTotal, Matrix.mul_one]
  congr 1
  simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc (K p.2)ᴴ, ← Matrix.mul_assoc (U p.1)ᴴ (U p.1),
    hU, Matrix.one_mul]

/-- Complete projections and normalized unitary coins preserve the normalized
reference Kraus family. -/
theorem projectedTwirlOperator_krausFamily
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (hP₂ : ∀ v, P v * P v = P v)
    (hTotal : ∑ v, P v = 1) (hU : ∀ j, (U j)ᴴ * U j = 1) (hK : IsKrausFamily K)
    (hCoin : (Fintype.card C : ℂ) * (star c * c) = 1) :
    IsKrausFamily (fun p : V × (C × R) => projectedTwirlOperator c P U K p.1 p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [cvqcPrivate5_sum_projectedTwirlOperator_gram c P U K hP hP₂ hTotal hU]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, hK, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (star c * c), hCoin, one_smul]

/-- The exact channel law on a given projected answer, on every input density
operator and before any classical acceptance conditions. -/
theorem projectedTwirlOperator_apply
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (v : V) (ρ : Matrix A A ℂ) :
    krausApply (projectedTwirlOperator c P U K v) ρ =
      P v * ((star c * c) • ∑ j, U j * krausApply K ρ * (U j)ᴴ) * P v := by
  have hOne (j : C) (r : R) :
      projectedTwirlOperator c P U K v (j, r) * ρ * (projectedTwirlOperator c P U K v (j, r))ᴴ =
        (star c * c) • (P v * (U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v) := by
    simp only [projectedTwirlOperator, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm c (star c)]
  unfold krausApply
  rw [Fintype.sum_prod_type]
  simp only [hOne, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

end QAlgorithms

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

theorem adaptiveRecords_length (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) : (adaptiveRecords P next i k a tr).length = k := by
  induction k generalizing i tr with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    simp only [adaptiveRecords,List.length_cons,ih]

private theorem cvqcPrivate6_reply_length {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    (reply s a).length = (s.map fun t => t.outW.length).getD 0 := by
  cases s with
  | none => rfl
  | some s =>
    change Qubits s.outW.length at a
    exact List.length_ofFn

/-- Every native record sees precisely the preceding prefix of the
final transcript, and reports exactly the number of bits its step exposes. -/
theorem adaptiveRecords_at (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) (j : ℕ) (rec : RoundRecord P.n)
    (hRec : (adaptiveRecords P next i k a tr)[j]? = some rec) :
    rec.1 = P.steps[i+j]? ∧
      rec.2.1 = next ((tr ++ (adaptiveRecords P next i k a tr).map Prod.snd).take (tr.length+j)) ∧
      rec.2.2.length = (rec.1.map fun s => s.outW.length).getD 0 := by
  induction k generalizing i tr j with
  | zero => simp [adaptiveRecords] at hRec
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    let word := (next tr,reply P.steps[i]? a)
    let past := tr ++ [word]
    cases j with
    | zero =>
      have he : (P.steps[i]?,word) = rec := Option.some.inj hRec
      subst rec
      refine ⟨by rw [Nat.add_zero],?_,cvqcPrivate6_reply_length _ _⟩
      rw [Nat.add_zero,List.take_append_length]
    | succ j =>
      have he : (adaptiveRecords P next (i+1) k tail past)[j]? = some rec := hRec
      obtain ⟨hStep,hMsg,hLen⟩ := ih (i+1) tail past j he
      refine ⟨?_,?_,hLen⟩
      · rw [hStep,show i+1+j = i+(j+1) by omega]
      · have hWords : tr ++ (adaptiveRecords P next i (k+1) (a,tail) tr).map Prod.snd =
            past ++ (adaptiveRecords P next (i+1) k tail past).map Prod.snd := by
          simp only [adaptiveRecords,List.map_cons,past,word,List.append_assoc,List.singleton_append]
        have hIndex : past.length+j = tr.length+(j+1) := by simp [past]; omega
        rw [hWords,← hIndex]
        exact hMsg

/-- A candidate replay coincides with the native one if its step word
matches the actual bounded schedule and its classical words agree at
each chronological slot. -/
theorem adaptiveRecords_eq_of_fields (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) (candidate : List (RoundRecord P.n))
    (hLen : candidate.length = k)
    (hSteps : ∀ j < k, (candidate.map Prod.fst)[j]? = some P.steps[i+j]?)
    (hWords : ∀ (j : ℕ) (act want : RoundRecord P.n), (adaptiveRecords P next i k a tr)[j]? = some act →
      candidate[j]? = some want → act.2 = want.2) :
    adaptiveRecords P next i k a tr = candidate := by
  apply List.ext_getElem
  · rw [adaptiveRecords_length,hLen]
  · intro j ha hb
    let act := (adaptiveRecords P next i k a tr)[j]
    let want := candidate[j]
    have hAct : (adaptiveRecords P next i k a tr)[j]? = some act := List.getElem?_eq_getElem ha
    have hWant : candidate[j]? = some want := List.getElem?_eq_getElem hb
    have hj : j < k := by rwa [hLen] at hb
    have hA := (adaptiveRecords_at P next i k a tr j act hAct).1
    have hB := hSteps j hj
    rw [List.getElem?_map,hWant,Option.map_some] at hB
    exact Prod.ext (hA.trans (Option.some.inj hB).symm) (hWords j act want hAct hWant)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePrefixPhysicalConditioning


set_option autoImplicit false

namespace QSampVerif.NativeIndependentPrefixes

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix

/-- Real expectation on the original conditional quantum payload. -/
noncomputable def conditionalEffect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  (acceptedEffect payload event state M / (↑(eventProbability event state) : ℂ)).re

/-- Real expectation on the output of the complete native repetition circuit. -/
noncomputable def circuitEffect {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  let L := onBanks r payload event hSep
  let out := runLayered (circuit L program) (zeroState (width r k d))
  (∑ x, star (out x) * (embedOp M (fallbackWire L) *ᵥ out) x).re

theorem eventProbability_le_one {d : ℕ} (event : Fin d) (state : QState d) (hNorm : bornWeight state = 1) :
    eventProbability event state ≤ 1 := by
  rw [← hNorm]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · positivity

/-- A common prefix event can be used as a physical conditional input. For
normalized effects the only error is the exponentially bounded failure
probability of the bounded repetition. -/
theorem circuit_effect_error {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (γ ζ : ℝ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hEvent : γ ≤ eventProbability event (runLayered program (zeroState d)))
    (hRepeats : Real.log (1 / ζ) / γ ≤ r)
    (hCond : 0 ≤ conditionalEffect payload event (runLayered program (zeroState d)) M ∧
      conditionalEffect payload event (runLayered program (zeroState d)) M ≤ 1)
    (hFallback : 0 ≤ (fallbackEffect M).re ∧ (fallbackEffect M).re ≤ 1) :
    |circuitEffect r payload event hSep program M -
      conditionalEffect payload event (runLayered program (zeroState d)) M| ≤ ζ := by
  let ψ := runLayered program (zeroState d)
  let p := eventProbability event ψ
  let u := (1 - p) ^ r
  let f := conditionalEffect payload event ψ M
  have hNorm : bornWeight ψ = 1 :=
    (runLayered_preserves_born_weight program _).trans (bornWeight_zeroState d)
  have hP : 0 < p := hγ.trans_le hEvent
  have hP₁ : p ≤ 1 := eventProbability_le_one event ψ hNorm
  have hu : 0 ≤ u := pow_nonneg (sub_nonneg.mpr hP₁) _
  have huζ : u ≤ ζ := source_repetition_failure p γ ζ r hγ hP₁ hEvent hζ hRepeats
  have hU : (↑u : ℂ) = (1 - (↑p : ℂ)) ^ r := by
    simp [u, Complex.ofReal_pow, Complex.ofReal_sub]
  have hMix := circuit_effect_mixture r payload event hSep program hP.ne' M
  change _ = (1 - (1 - (↑p : ℂ)) ^ r) * (acceptedEffect payload event ψ M / (↑p : ℂ)) +
    (1 - (↑p : ℂ)) ^ r * fallbackEffect M at hMix
  have hReal : circuitEffect r payload event hSep program M = (1 - u) * f + u * (fallbackEffect M).re := by
    have h := congrArg Complex.re hMix
    rw [← hU] at h
    simpa [circuitEffect, f, conditionalEffect, Complex.mul_re, Complex.sub_re, Complex.add_re] using h
  have hDiff : circuitEffect r payload event hSep program M - f = u * ((fallbackEffect M).re - f) := by
    rw [hReal]
    ring
  have hRange : |(fallbackEffect M).re - f| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hFallback.1, hCond.2], by linarith [hFallback.2, hCond.1]⟩
  change |circuitEffect r payload event hSep program M - f| ≤ ζ
  rw [hDiff, abs_mul, abs_of_nonneg hu]
  exact ((mul_le_mul_of_nonneg_left hRange hu).trans_eq (mul_one _)).trans huζ

end QSampVerif.NativeIndependentPrefixes

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_WeightedSourceMoment


set_option autoImplicit false

namespace QSampVerif

/-- The score deficit determined by the test and win counters. -/
def SourceCounters.deficit {i K d : ℕ} (ω : ℝ) (x : SourceCounters i K d) : ℝ :=
  ω * x.tests.val - x.wins.val

/-- The accepted failure payoff, with score rejection and abort both assigned zero. -/
noncomputable def sourceAcceptedPayoff {i K d : ℕ} (ω s h : ℝ) (x : SourceCounters i K d) : ℝ :=
  if x.deficit ω ≤ h ∧ x.aborted = false then Real.exp (s * x.failures.val) else 0

private lemma cvqcPrivate8_sourceAcceptedPayoff_bounds {i K d : ℕ} (ω s h : ℝ) (hs : 0 ≤ s)
    (x : SourceCounters i K d) :
    sourceAcceptedPayoff ω s h x ∈ Set.Icc 0 (Real.exp (s * d)) := by
  have hCount : (x.failures.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ x.failures.isLt
  unfold sourceAcceptedPayoff
  split
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCount hs)⟩
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private noncomputable def cvqcPrivate8_tiltedWeight {i K d : ℕ} (ω s v : ℝ) (x : SourceCounters i K d) : ℝ :=
  Real.exp (s * x.failures.val - v * x.deficit ω)

private noncomputable def cvqcPrivate8_attemptTilt (ω s v : ℝ) (a : SourceAttempt) : ℝ :=
  Real.exp (s * a.failureIncrement - v * a.deficitIncrement ω)

private lemma cvqcPrivate8_tiltedWeight_lawful {i K d : ℕ} (ω s v : ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i + 1) K d) (h : x.Lawful a y) :
    cvqcPrivate8_tiltedWeight ω s v y = cvqcPrivate8_tiltedWeight ω s v x * cvqcPrivate8_attemptTilt ω s v a := by
  obtain ⟨hTests, hWins, _, hFails, _, _⟩ := h
  have hCount : (y.failures.val : ℝ) = x.failures.val + a.failureIncrement := by
    cases a <;> simp only [SourceAttempt.failureIncrement] <;> exact_mod_cast hFails
  have hDeficit : y.deficit ω = x.deficit ω + a.deficitIncrement ω := by
    cases a <;>
      simp only at hTests hWins <;>
      simp only [SourceAttempt.deficitIncrement, SourceCounters.deficit] <;>
      push_cast [hTests, hWins] <;> ring
  simp only [cvqcPrivate8_tiltedWeight, cvqcPrivate8_attemptTilt, ← Real.exp_add, hCount, hDeficit]
  congr 1
  ring

private lemma cvqcPrivate8_sum_attemptTilt (q w p ω s v : ℝ) :
    counterAttemptRate q w p .keep * cvqcPrivate8_attemptTilt ω s v .keep +
      counterAttemptRate q w p .keepFailure * cvqcPrivate8_attemptTilt ω s v .keepFailure +
      counterAttemptRate q w p .testLoss * cvqcPrivate8_attemptTilt ω s v .testLoss +
      counterAttemptRate q w p .testWin * cvqcPrivate8_attemptTilt ω s v .testWin =
    q * (1 + p * (Real.exp s - 1)) +
      (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω))) := by
  simp only [counterAttemptRate, cvqcPrivate8_attemptTilt, SourceAttempt.failureIncrement,
    SourceAttempt.deficitIncrement, mul_zero, sub_zero, zero_sub, Real.exp_zero, mul_one]
  rw [show -(v * ω) = -v * ω by ring, show -(v * (ω - 1)) = v * (1 - ω) by ring]
  ring

private lemma cvqcPrivate8_tiltedCounter_row_le {i K d : ℕ} (x : SourceCounters i K d)
    (J : SourceAttempt → SourceCounters (i + 1) K d → ℝ) (q w p ω rC L s v : ℝ)
    (hLawful : ∀ a y, J a y ≠ 0 → x.Lawful a y)
    (hJoint : ∀ a, ∑ y, J a y = counterAttemptRate q w p a)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hw : w ≤ ω)
    (hp : p ≤ rC * (ω - w)) (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ y, eraseCounterAttempt J y * cvqcPrivate8_tiltedWeight ω s v y ≤
      cvqcPrivate8_tiltedWeight ω s v x * Real.exp (v ^ 2 / 8) := by
  have hForAttempt (a : SourceAttempt) :
      ∑ y, J a y * cvqcPrivate8_tiltedWeight ω s v y =
        counterAttemptRate q w p a * (cvqcPrivate8_tiltedWeight ω s v x * cvqcPrivate8_attemptTilt ω s v a) := by
    rw [← hJoint, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : J a y = 0
    · simp [h]
    · rw [cvqcPrivate8_tiltedWeight_lawful ω s v x a y (hLawful a y h)]
  simp only [eraseCounterAttempt, add_mul, Finset.sum_add_distrib, hForAttempt]
  calc
    _ = cvqcPrivate8_tiltedWeight ω s v x *
      (q * (1 + p * (Real.exp s - 1)) +
        (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)))) := by
      rw [← cvqcPrivate8_sum_attemptTilt]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sourceMoment_one_step q w ω p rC L s v hq.1 hq.2 hω.2 hw hs hv hvLog hp hCost hBalance).trans
        (sourceMoment_centered_mgf_le q ω v hq hω)) (Real.exp_pos _).le

private lemma cvqcPrivate8_counterKernel_dist {K d : ℕ} (μ : SourceCounters 0 K d → ℝ)
    (Kern : (i : ℕ) → SourceCounters i K d → SourceCounters (i + 1) K d → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ Kern i x y) (hNorm : ∀ i x, ∑ y, Kern i x y = 1) (i : ℕ) :
    (∀ x, 0 ≤ runFiniteKernels μ Kern i x) ∧ (∑ x, runFiniteKernels μ Kern i x = 1) := by
  induction i with
  | zero => exact ⟨hμ, hμNorm⟩
  | succ i ih =>
    simp only [runFiniteKernels, applyFiniteKernel]
    refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (ih.1 x) (hK i x y), ?_⟩
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hNorm, mul_one, ih.2]

private lemma cvqcPrivate8_counterJoint_nonneg {K d : ℕ}
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hJ : ∀ i x a y, 0 ≤ J i x a y) (i : ℕ) (x : SourceCounters i K d)
    (y : SourceCounters (i + 1) K d) : 0 ≤ eraseCounterAttempt (J i x) y := by
  unfold eraseCounterAttempt
  exact add_nonneg (add_nonneg (add_nonneg (hJ i x _ y) (hJ i x _ y)) (hJ i x _ y)) (hJ i x _ y)

private lemma cvqcPrivate8_counterJoint_norm {K d : ℕ}
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hJoint : ∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) (x : SourceCounters i K d) : ∑ y, eraseCounterAttempt (J i x) y = 1 := by
  simp only [eraseCounterAttempt, Finset.sum_add_distrib, hJoint, counterAttemptRate]
  ring

/-- Finite-kernel form of the exact conditional-drift moment bound. It uses the same
one-step compensation and centered moment estimates as the filtration proof. -/
theorem sourceMoment_finite_kernel {K d : ℕ} (N : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hInit : ∀ x, μ x ≠ 0 → x.failures.val = 0)
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω rC L s v δ : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hJ : ∀ i x a y, 0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y))
    (hJoint : ∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w i x) (p i x) a)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hRates : ∀ i x, w i x ≤ ω ∧ p i x ≤ rC * (ω - w i x))
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, runFiniteKernels μ (fun i x => eraseCounterAttempt (J i x)) N x *
        sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) := by
  let Kern (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  let T (i : ℕ) := runFiniteKernels μ Kern i
  let c := Real.exp (v ^ 2 / 8)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hProb := cvqcPrivate8_counterKernel_dist μ Kern hμ hμNorm
    (cvqcPrivate8_counterJoint_nonneg J fun i x a y => (hJ i x a y).1) (cvqcPrivate8_counterJoint_norm J q w p hJoint)
  have hTilt (i : ℕ) : ∑ x, T i x * cvqcPrivate8_tiltedWeight ω s v x ≤ c ^ i := by
    induction i with
    | zero =>
      rw [pow_zero, ← hμNorm]
      apply Finset.sum_le_sum
      intro x _
      change μ x * cvqcPrivate8_tiltedWeight ω s v x ≤ μ x
      by_cases hx : μ x = 0
      · simp [hx]
      · have hZero : x.deficit ω = 0 := by simp [SourceCounters.deficit]
        simp [cvqcPrivate8_tiltedWeight, hInit x hx, hZero]
    | succ i ih =>
      have hRow (x : SourceCounters i K d) :
          ∑ y, Kern i x y * cvqcPrivate8_tiltedWeight ω s v y ≤ cvqcPrivate8_tiltedWeight ω s v x * c :=
        cvqcPrivate8_tiltedCounter_row_le x (J i x) q (w i x) (p i x) ω rC L s v
          (fun a y => (hJ i x a y).2) (hJoint i x) hq hω (hRates i x).1 (hRates i x).2
          hs hv hvLog hCost hBalance
      calc
        _ = ∑ x, T i x * ∑ y, Kern i x y * cvqcPrivate8_tiltedWeight ω s v y := by
          simp only [T, runFiniteKernels, applyFiniteKernel, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc, ← Finset.mul_sum]
        _ ≤ ∑ x, T i x * (cvqcPrivate8_tiltedWeight ω s v x * c) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hRow x) ((hProb i).1 x)
        _ ≤ c ^ (i + 1) := by
          simp only [← mul_assoc, ← Finset.sum_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right ih hc
  have hPayoff (x : SourceCounters N K d) :
      sourceAcceptedPayoff ω s (δ * N) x ≤ Real.exp (v * (δ * N)) * cvqcPrivate8_tiltedWeight ω s v x := by
    unfold sourceAcceptedPayoff cvqcPrivate8_tiltedWeight
    rw [← Real.exp_add]
    split
    · rename_i h
      apply Real.exp_le_exp.mpr
      have hScale := mul_le_mul_of_nonneg_left h.1 hv
      linarith only [hScale]
    · exact (Real.exp_pos _).le
  calc
    _ ≤ ∑ x, T N x * (Real.exp (v * (δ * N)) * cvqcPrivate8_tiltedWeight ω s v x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hPayoff x) ((hProb N).1 x)
    _ = Real.exp (v * (δ * N)) * ∑ x, T N x * cvqcPrivate8_tiltedWeight ω s v x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp (v * (δ * N)) * c ^ N :=
      mul_le_mul_of_nonneg_left (hTilt N) (Real.exp_pos _).le
    _ = _ := by
      rw [show c = Real.exp (v ^ 2 / 8) from rfl, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Bounded real tests are Lipschitz in finite total variation with constant their range. -/
theorem finitePayoff_tv_le {S : Type*} [Fintype S] (μ ν f : S → ℝ) (M : ℝ)
    (hμ : ∑ x, μ x = 1) (hν : ∑ x, ν x = 1) (hf : ∀ x, f x ∈ Set.Icc 0 M) :
    |(∑ x, μ x * f x) - (∑ x, ν x * f x)| ≤ M * finiteTvDist μ ν := by
  let g (x : S) := μ x - ν x
  have hZero : ∑ x, g x = 0 := by simp [g, Finset.sum_sub_distrib, hμ, hν]
  have hShift : (∑ x, μ x * f x) - (∑ x, ν x * f x) = ∑ x, g x * (f x - M / 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hZero, zero_mul, sub_zero]
    simp only [g, sub_mul, Finset.sum_sub_distrib]
  rw [hShift]
  calc
    _ ≤ ∑ x, |g x * (f x - M / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |g x| * (M / 2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
    _ = _ := by
      rw [← Finset.sum_mul]
      unfold finiteTvDist
      change (∑ x, |g x|) * (M / 2) = M * ((1 / 2 : ℝ) * (∑ x, |g x|))
      ring

/-- Weighted accepted moment of the original finite counter process. The hypotheses are the
approximate conditional drift and the counting budget from the source comparison lemma. -/
theorem sourceWeightedAcceptedMoment {K d : ℕ} (N R : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hInit : ∀ x, μ x ≠ 0 → x.failures.val = 0)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hDest : ∀ i x a y, 0 ≤ dest i x a y) (hDestNorm : ∀ i x a, ∑ y, dest i x a y = 1)
    (hLawful : ∀ i x a y,
      counterAttemptMass q (w i x) (p i x) (dest i x) a y ≠ 0 → x.Lawful a y)
    (hEvents : ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ R)
    (hApprox : ∀ i < N, ∀ x, γ ≤ runFiniteKernels μ (sourceCounterKernel q w p dest) i x →
      w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, runFiniteKernels μ (sourceCounterKernel q w p dest) N x *
        sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) + Real.exp (s * d) * (R * γ + 2 * N * ε) := by
  obtain ⟨J, w', p', hJ, hJoint, hRates, hTV⟩ :=
    sourceCounterComparison N R μ hμ hμNorm w p dest q ω r C₀ ε γ hq hω hr hC hε hγ hw hp hDest
      hDestNorm hLawful hEvents hApprox
  let original := sourceCounterKernel q w p dest
  let compared (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  let F := sourceAcceptedPayoff (K := K) (d := d) (i := N) ω s (δ * N)
  have hOrigJointPos (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
      (y : SourceCounters (i + 1) K d) :
      0 ≤ counterAttemptMass q (w i x) (p i x) (dest i x) a y := by
    unfold counterAttemptMass
    apply mul_nonneg _ (hDest i x a y)
    cases a with
    | keep => exact mul_nonneg hq.1 (sub_nonneg.mpr (hp i x).2)
    | keepFailure => exact mul_nonneg hq.1 (hp i x).1
    | testLoss => exact mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr (hw i x).2)
    | testWin => exact mul_nonneg (sub_nonneg.mpr hq.2) (hw i x).1
  have hOrigJoint (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
      ∑ y, counterAttemptMass q (w i x) (p i x) (dest i x) a y = counterAttemptRate q (w i x) (p i x) a := by
    simp only [counterAttemptMass, ← Finset.mul_sum, hDestNorm, mul_one]
  have hOrigNorm := (cvqcPrivate8_counterKernel_dist μ original hμ hμNorm (cvqcPrivate8_counterJoint_nonneg _ hOrigJointPos)
    (cvqcPrivate8_counterJoint_norm _ q w p hOrigJoint) N).2
  have hCompareNorm := (cvqcPrivate8_counterKernel_dist μ compared hμ hμNorm
    (cvqcPrivate8_counterJoint_nonneg J fun i x a y => (hJ i x a y).1) (cvqcPrivate8_counterJoint_norm J q w' p' hJoint) N).2
  have hExact := sourceMoment_finite_kernel N μ hμ hμNorm hInit J q ω (r * C₀) L s v δ w' p'
    hJ hJoint hq hω (fun i x => ⟨(hRates i x).1.2, (hRates i x).2.1.2⟩) hs hv hvLog hCost hBalance
  have hDiff := (finitePayoff_tv_le _ _ F (Real.exp (s * d)) hOrigNorm hCompareNorm
    (cvqcPrivate8_sourceAcceptedPayoff_bounds ω s (δ * N) hs)).trans
      (mul_le_mul_of_nonneg_left hTV (Real.exp_pos _).le)
  change |(∑ x, runFiniteKernels μ original N x * F x) -
    (∑ x, runFiniteKernels μ compared N x * F x)| ≤ _ at hDiff
  change (∑ x, runFiniteKernels μ compared N x * F x) ≤ _ at hExact
  change (∑ x, runFiniteKernels μ original N x * F x) ≤ _
  linarith only [(abs_le.mp hDiff).2, hExact]

/-- The numerical choices in the source protocol ensure that the tilt stays below
`log 2` and the exponent in the accepted-moment bound is at most `1.01 d`.
The coefficient budget can be any number at least one, including the paper's 63. -/
theorem sourceMoment_parameter_bounds (K d : ℕ) (hd : 1 ≤ d) (hdK : d ≤ K)
    (C₀ Ccoef : ℝ) (hC₀ : 1 ≤ C₀) (hCoeff : 1 ≤ Ccoef) :
    let β : ℝ := d / K
    let L := C₀ * (8192 * Ccoef ^ 2 / β - β / 2)
    let q := β / (4 * L ^ 2)
    let δ := β / (16 * L)
    let N := ⌈4 * (K : ℝ) / q⌉₊
    let v := 2 * q * L / (1 - q)
    0 < q ∧ q ≤ ((2 : ℝ) ^ 26)⁻¹ ∧
      0 ≤ v ∧ v ≤ ((2 : ℝ) ^ 12)⁻¹ ∧ v ≤ Real.log 2 ∧
      v * δ * N + N * v ^ 2 / 8 ≤ (101 / 100 : ℝ) * d := by
  let β : ℝ := d / K
  let L := C₀ * (8192 * Ccoef ^ 2 / β - β / 2)
  let q := β / (4 * L ^ 2)
  let δ := β / (16 * L)
  let N := ⌈4 * (K : ℝ) / q⌉₊
  let v := 2 * q * L / (1 - q)
  change 0 < q ∧ q ≤ ((2 : ℝ) ^ 26)⁻¹ ∧
    0 ≤ v ∧ v ≤ ((2 : ℝ) ^ 12)⁻¹ ∧ v ≤ Real.log 2 ∧
    v * δ * N + N * v ^ 2 / 8 ≤ (101 / 100 : ℝ) * d
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hd.trans hdK
  have hKPos : (0 : ℝ) < K := by linarith
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hβ : 0 < β := div_pos hdPos hKPos
  have hβOne : β ≤ 1 := (div_le_one hKPos).mpr (by exact_mod_cast hdK)
  have hβK : β * K = d := div_mul_cancel₀ _ hKPos.ne'
  have hCoeffSq : (1 : ℝ) ≤ Ccoef ^ 2 := one_le_pow₀ hCoeff
  have hFraction : (8192 : ℝ) ≤ 8192 * Ccoef ^ 2 / β := (le_div_iff₀ hβ).mpr (by linarith)
  have hL : 4096 ≤ L := by
    have hInterior : (4096 : ℝ) ≤ 8192 * Ccoef ^ 2 / β - β / 2 := by linarith
    have hMult := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ 8192 * Ccoef ^ 2 / β - β / 2 by linarith)
    dsimp only [L]
    linarith
  have hLPos : 0 < L := by linarith
  have hLDen : 0 < 4 * L ^ 2 := by positivity
  have hq : 0 < q := div_pos hβ hLDen
  have hqBound : q ≤ ((2 : ℝ) ^ 26)⁻¹ := by
    apply (div_le_iff₀ hLDen).mpr
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4096) hL 2
    norm_num at hs ⊢
    linarith
  have hqSmall : q ≤ (1 / 1000 : ℝ) := hqBound.trans (by norm_num)
  have hqOne : q < 1 := by linarith
  have hOneSub : 0 < 1 - q := sub_pos.mpr hqOne
  have hQL : q * (4 * L ^ 2) = β := div_mul_cancel₀ _ hLDen.ne'
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hvEq : v = β / (2 * L * (1 - q)) := by
    have hNum : 2 * q * L = β / (2 * L) :=
      (eq_div_iff (by positivity : (2 : ℝ) * L ≠ 0)).mpr (by nlinarith only [hQL])
    dsimp only [v]
    rw [hNum, div_div]
  have hvBound : v ≤ ((2 : ℝ) ^ 12)⁻¹ := by
    rw [hvEq]
    apply (div_le_iff₀ (by positivity : 0 < 2 * L * (1 - q))).mpr
    have hDen : (4096 : ℝ) ≤ (2 * L) * (1 - q) := by
      calc
        _ = (2 * 4096) * (1 / 2 : ℝ) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    norm_num
    linarith
  have hvLog : v ≤ Real.log 2 := by
    have hLog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hLog
    norm_num at hLog hvBound
    linarith
  refine ⟨hq, hqBound, hv, hvBound, hvLog, ?_⟩
  have hCeil : (N : ℝ) ≤ 4 * K / q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hqN : q * N ≤ 4 * K + q := by
    calc
      _ ≤ q * (4 * K / q + 1) := mul_le_mul_of_nonneg_left hCeil hq.le
      _ = _ := by field_simp [hq.ne']
  let t := (1 - q)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hOneSub.le
  have htBound : t ≤ (1002 / 1000 : ℝ) := by
    rw [show t = 1 / (1 - q) by simp [t, one_div]]
    apply (div_le_iff₀ hOneSub).mpr
    linarith
  have htSq := pow_le_pow_left₀ ht htBound 2
  let A := q * N * β / 8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hABound : A ≤ (501 / 1000 : ℝ) * d := by
    have hqNK : q * N ≤ (4.008 : ℝ) * K := by linarith
    have hMul := mul_le_mul_of_nonneg_right hqNK hβ.le
    have hKB : (K : ℝ) * β = d := by rw [mul_comm, hβK]
    dsimp only [A]
    nlinarith only [hMul, hKB]
  have hvT : v = 2 * q * L * t := by rw [show v = 2 * q * L / (1 - q) from rfl, div_eq_mul_inv]
  have hδL : δ * L = β / 16 := by
    dsimp only [δ]
    field_simp [hLPos.ne']
  have hLinear : v * δ * N = A * t := by
    rw [hvT]
    calc
      _ = (q * N * 2 * t) * (δ * L) := by ring
      _ = _ := by rw [hδL]; dsimp only [A]; ring
  have hQuadratic : N * v ^ 2 / 8 = A * t ^ 2 := by
    rw [hvT]
    calc
      _ = (q * N / 8) * t ^ 2 * (q * (4 * L ^ 2)) := by ring
      _ = _ := by rw [hQL]; dsimp only [A]; ring
  rw [hLinear, hQuadratic, ← mul_add]
  calc
    _ ≤ ((501 / 1000 : ℝ) * d) * ((1002 / 1000 : ℝ) + (1002 / 1000 : ℝ) ^ 2) :=
      mul_le_mul hABound (add_le_add htBound htSq) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hdPos]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFactorizableAcceptance


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Kronecker

/-- A checked prefix receives the original ciphertext reference weight. The
normalization includes its entire adaptive record and all rejected branches
that were discarded by the prefix. -/
theorem factorizablePrefix_reference_budget {A B C R : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype R] [DecidableEq B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (attack : Matrix B A ℂ)
    (history : SourceBranchInstrument B C R) :
    (∑ r, refMass (attack * Ω * attackᴴ) (history.op r)) ≤ refMass Ω attack :=
  referenceMass_family_le (attack * Ω * attackᴴ) (hΩ.mul_mul_conjTranspose_same attack) history.op history.gram_le

private theorem cvqcPrivate9_cutAndChoose_exponential (h : ℝ) (k : ℕ) (hSupport : h ≤ k) :
    (3 / 4 : ℝ)^k ≤ 2 * Real.exp (-h / 16) := by
  have hBase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc
    _ ≤ Real.exp (-(1 / 4)) ^ k := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(k : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-h / 16) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ ≤ _ := by linarith [Real.exp_pos (-h / 16)]

/-- Unsound preparation contributes at most the actual hidden-color
cut-and-choose rate times the live ciphertext reference mass. The input
records may share a joint residual quantum workspace. -/
theorem factorizablePreparationTail_le {V W R O : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W] [Fintype R] [Fintype O]
    (J n : ℕ) (h μ : ℝ) (bank : Fin J → Finset V) (support : Fin J → R → Finset V)
    (hBank : ∀ j, (bank j).card = 2 * n) (hSize : ∀ j r, h ≤ (support j r).card)
    (hSubset : ∀ j r, support j r ⊆ bank j)
    (measured : Fin J → R → V → Finset W) (color flip : Fin J → R → V → W → Bool)
    (hDetect : ∀ j r i, i ∈ support j r → ∃ w ∈ measured j r i, flip j r i w = true)
    (mass : Fin J → R → ℝ) (hMass : ∀ j r, 0 ≤ mass j r)
    (hPrefix : ∀ j, ∑ r, mass j r ≤ μ)
    (bad : Fin J → R → O → ℝ)
    (hBad : ∀ j r, ∑ o, bad j r o ≤ mass j r *
      ((∑ real ∈ (bank j).powersetCard n, trapColorsAllPass (bank j \ real)
        (cutAndChoosePasses (measured j r) (color j r) (flip j r))) / ((bank j).powersetCard n).card)) :
    (∑ j, ∑ r, ∑ o, bad j r o) ≤ (2 * J * Real.exp (-h / 16)) * μ := by
  let ε := 2 * Real.exp (-h / 16)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hOne (j : Fin J) (r : R) : ∑ o, bad j r o ≤ ε * mass j r := by
    refine (hBad j r).trans ?_
    rw [mul_comm ε]
    apply mul_le_mul_of_nonneg_left _ (hMass j r)
    exact (cutAndChoose_pauliFlags_accept_le (bank j) (support j r) n (hBank j) (hSubset j r)
      (measured j r) (color j r) (flip j r) (fun i hi => hDetect j r i hi)).trans
      (cvqcPrivate9_cutAndChoose_exponential h _ (hSize j r))
  calc
    _ ≤ ∑ _ : Fin J, ε * μ := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => hOne j r).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hPrefix j) hε
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]; ring

/-- Record the first high-weight decoded measurement and average over its
actual secret permutation before applying the conditional prefix budget. -/
theorem factorizableAuthenticationTail_le {V R O : Type*}
    [Fintype V] [DecidableEq V] [Fintype R] [Fintype O]
    (M n dist : ℕ) (μ : ℝ) (hV : Fintype.card V = 3 * n)
    (support free : Fin M → R → Finset V) (hSize : ∀ j r, dist ≤ (support j r).card)
    (hFree : ∀ j r, (free j r).card = 2 * n)
    (mass : Fin M → R → ℝ) (hMass : ∀ j r, 0 ≤ mass j r)
    (hPrefix : ∀ j, ∑ r, mass j r ≤ μ)
    (bad : Fin M → R → Equiv.Perm V → O → ℝ)
    (hBad : ∀ j r π, ∑ o, bad j r π o ≤
      if (support j r).map π.toEmbedding ⊆ free j r then mass j r else 0) :
    (∑ j, ∑ r, ∑ o, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π, bad j r π o) ≤
      (M * (2 / 3 : ℝ)^dist) * μ := by
  let ε := (2 / 3 : ℝ)^dist
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hOne (j : Fin M) (r : R) :
      (∑ o, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π, bad j r π o) ≤ ε * mass j r := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_comm ε]
    exact highWeightMeasurement_mass_le n dist hV (support j r) (free j r)
      (hSize j r) (hFree j r) (mass j r) (hMass j r) (fun π => ∑ o, bad j r π o) (hBad j r)
  calc
    _ ≤ ∑ _ : Fin M, ε * μ := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => hOne j r).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hPrefix j) hε
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]; ring

/-- The accepted ideal part disappears after centering. Every positive error
contribution costs at most twice its actual trace mass. -/
theorem factorizableAccepted_centered_le {O : Type*} [Fintype O]
    (target prep auth : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hPrep : ∀ o, 0 ≤ prep o) (hAuth : ∀ o, 0 ≤ auth o)
    (q prepBound authBound : ℝ) (hP : ∑ o, prep o ≤ prepBound) (hA : ∑ o, auth o ≤ authBound) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (fun o => ((q * target o + prep o + auth o : ℝ) : ℂ))) ≤ 2 * (prepBound + authBound) := by
  let exceptional (o : O) := prep o + auth o
  have h := centeredAccepted_le_bad_mass target exceptional q hTarget hNorm
    (fun o => add_nonneg (hPrep o) (hAuth o))
  have hInput (o : O) : q * target o + exceptional o = q * target o + prep o + auth o := by
    unfold exceptional
    ring
  simp only [hInput] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [exceptional, Finset.sum_add_distrib] using add_le_add hP hA

/-- The relative terminal probability follows from its retained auxiliary
marginal. The conditional ciphertext can still be entangled with that
auxiliary system before the unchecked terminal pad is averaged. -/
theorem factorizableTerminalSample_mass {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (X : Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ)
    (aux : Matrix R R ℂ) (w : ℝ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ)
    (hMarginal : traceExtracted X = (w : ℂ) • aux) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K =
      w * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux) K := by
  let W := Fin n → ZMod 2
  let P (x z : W) := binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)
  have h := congrArg (fun X : Matrix (W × R) (W × R) ℂ => refMass X K) (unusedTerminal_pad_erasure X)
  change refMass ((1 / (Fintype.card W : ℂ)^2) •
    ∑ x : W, ∑ z : W, P x z * X * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted X) K at h
  have hScale : (1 / (Fintype.card W : ℂ)^2) = ((1 / (Fintype.card W : ℝ)^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hMarginal, Matrix.kronecker_smul, hScale] at h
  simpa only [refMass_realScale, refMass_sum] using h

/-- The accepted contribution of the good histories has the target
proportions after the actual terminal pad average and all history refinements. -/
theorem factorizableTerminalSample_good_sum {n : ℕ} {R B H O : Type*}
    [Fintype R] [Fintype B] [Fintype H] [Fintype O] [DecidableEq R]
    (X : H → O → Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ)
    (aux : H → Matrix R R ℂ) (K : H → Matrix B ((Fin n → ZMod 2) × R) ℂ)
    (target : O → ℝ) (hMarginal : ∀ h o, traceExtracted (X h o) = (target o : ℂ) • aux h) :
    let W := Fin n → ZMod 2
    let q := ∑ h, refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux h) (K h)
    ∀ o, (∑ h, (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X h o * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (K h)) =
      q * target o := by
  dsimp only
  intro o
  simp only [factorizableTerminalSample_mass _ _ _ _ (hMarginal _ _), ← Finset.mul_sum]
  ring

/-- Section 13's native fault coefficient combines failed preparation
checks and incorrectly accepted encoded measurements. -/
noncomputable def nativeFactorizableError (J M distance : ℕ) (h : ℝ) : ℝ :=
  2 * J * Real.exp (-h / 16) + M * (2 / 3 : ℝ)^distance

theorem nativeFactorizableError_nonneg (J M distance : ℕ) (h : ℝ) :
    0 ≤ nativeFactorizableError J M distance h := by unfold nativeFactorizableError; positivity

/-- The centered bound for the actual three-way accepted partition. The
good component comes from the terminal pad identity and the two exceptions
use their physical counting estimates. -/
theorem factorizableNative_positive_bound {O : Type*} [Fintype O]
    (J M distance : ℕ) (h μ q : ℝ) (target good prep auth : O → ℝ)
    (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hGood : ∀ o, good o = q * target o)
    (hPrep : ∀ o, 0 ≤ prep o) (hAuth : ∀ o, 0 ≤ auth o)
    (hP : ∑ o, prep o ≤ (2 * J * Real.exp (-h / 16)) * μ)
    (hA : ∑ o, auth o ≤ (M * (2 / 3 : ℝ)^distance) * μ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (fun o => ((good o + prep o + auth o : ℝ) : ℂ))) ≤ 2 * nativeFactorizableError J M distance h * μ := by
  simp only [hGood, nativeFactorizableError]
  rw [mul_assoc, add_mul]
  exact factorizableAccepted_centered_le target prep auth hTarget hNorm hPrep hAuth q _ _ hP hA

/-- The positive native partition gives the correct signed cross-term bound
with the factor `4 * 16^d`, keeping both branches' individual reference weights. -/
theorem factorizableNative_cross_bound {I A B O : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype O] [DecidableEq A] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)] (S U : Finset I)
    (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (T : Matrix (∀ i, R i) (∀ i, R i) ℂ →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (hPartition : ∀ u : ∀ i, EuclideanSpace ℂ (R i),
      (∀ i, ‖u i‖ ≤ 1) → (∀ i, i ∉ S ∪ U → u i = a i) → ∀ N : Matrix B A ℂ,
      ∃ q : ℝ, ∃ good prep auth : O → ℝ,
        T (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ) =
          (fun o => ((good o + prep o + auth o : ℝ) : ℂ)) ∧
        (∀ o, good o = q * target o) ∧ (∀ o, 0 ≤ prep o) ∧ (∀ o, 0 ≤ auth o) ∧
        (∑ o, prep o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, auth o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (T (copywiseOuterProduct a b) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply acceptedPreparationCross_le S U d hS hU a b ha hb hAgree F X K L _ T _
    (nativeFactorizableError_nonneg J M distance h)
  intro u hu hOutside N
  obtain ⟨q, good, prep, auth, he, hGood, hPrep, hAuth, hP, hA⟩ := hPartition u hu hOutside N
  rw [he]
  exact factorizableNative_positive_bound J M distance h _ q target good prep auth hTarget hNorm hGood hPrep hAuth hP hA

/-- Sum the actual centered native error over the signed source expansion.
The refined answer and Fourier factors enter before the conservative
coefficient bound used for parameter choice. -/
theorem factorizableNative_signed_expansion_bound {O H I R : Type*}
    [Fintype O] [Fintype H] [Fintype I] [Fintype R]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℂ) (coeff : H → ℂ)
    (output : H → I → I → R → O → ℂ) (mass : H → I → R → ℝ)
    (hMass : ∀ s i r, 0 ≤ mass s i r)
    (hCross : ∀ s i j r,
      acceptedL1 (centerAccepted target (output s i j r)) ≤
        4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (mass s i r * mass s j r))
    (hW : (∑ s, ‖coeff s‖ * (∑ i, Real.sqrt (∑ r, mass s i r)) ^ 2) ≤
      (2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2 ^ 9 * 2 * 50)^j) :
    acceptedL1 (centerAccepted target (∑ s, coeff s • ∑ i, ∑ j, ∑ r, output s i j r)) ≤
      4 * 16 ^ d * ((2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60 * j)) *
        nativeFactorizableError J M distance h :=
  centeredPreparationExpansion_le target coeff output mass hMass d _ _
    (nativeFactorizableError_nonneg J M distance h) hCross (hW.trans (preparationFullCoefficient_le K d t))

/-- The weighted native coefficient with the paper's security choices is
bounded by the explicit negative-cubic exponent. -/
theorem factorizableNative_weighted_parameter_bound (μ K h distance J M : ℕ) (B : ℝ)
    (hμ : 1 ≤ μ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hCountK : (K : ℝ) ≤ Real.exp (B * μ))
    (hCounts : (2 * J + M : ℝ) ≤ Real.exp (B * μ))
    (hh : μ ^ 3 ≤ h) (hDistance : μ ^ 3 ≤ distance) :
    let d := 8 * μ
    let t := 256 * d
    4 * (16 : ℝ)^d * ((2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60 * j)) *
        nativeFactorizableError J M distance h ≤
      4 * Real.exp ((2569 + 9 * B) * (μ : ℝ)^2 - (μ : ℝ)^3 / 16) := by
  dsimp only
  have hBound := weighted_native_error_le μ K h distance J M B hμ hK hB hCountK hCounts hh hDistance
  have hFour := mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 4)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, ← pow_mul, nativeFactorizableError,
    mul_assoc] using hFour

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PhysicalGateRecords


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive cvqcPrivate10_Stack where
  | input | reversed | output
  deriving DecidableEq

private instance cvqcPrivate10_instFintypeStack : Fintype cvqcPrivate10_Stack where
  elems := {.input,.reversed,.output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate10_Label where
  | tag | field (remaining : Fin 3) | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate10_frameBody (s : Str) : Str := s.flatMap fun b => [true,b]

private def cvqcPrivate10_writes (s : Str) : List (cvqcPrivate10_Stack × Bool) := s.map fun b => (.reversed,b)

private def cvqcPrivate10_afterField (remaining : Fin 3) : cvqcPrivate10_Label :=
  if h : 0 < remaining.val then .field ⟨remaining.val-1,by omega⟩ else .tag

private def cvqcPrivate10_terminator (remaining : Fin 3) : Str :=
  [true,false] ++ if remaining.val = 0 then [false] else []

private def cvqcPrivate10_program : cvqcPrivate10_Label → Stmt cvqcPrivate10_Stack cvqcPrivate10_Label
  | .tag => onPop .input (fun b => write (cvqcPrivate10_writes [true,b]) (jump (.field (if b then 2 else 0)))) (jump .finish)
  | .field remaining => scanUnary .input (cvqcPrivate10_writes [true,true]) (.field remaining)
      (write (cvqcPrivate10_writes (cvqcPrivate10_terminator remaining)) (jump (cvqcPrivate10_afterField remaining)))
  | .finish => sweep .reversed (fun b => [(.output,b)]) .finish .halt

private abbrev cvqcPrivate10_Config := Cfg cvqcPrivate10_Stack cvqcPrivate10_Label
private abbrev cvqcPrivate10_Run (a b : cvqcPrivate10_Config) (n : ℕ) := EvalsToInTime (TM2.step cvqcPrivate10_program) a (some b) n

private def cvqcPrivate10_store (input rev out : Str) : Stacks cvqcPrivate10_Stack
  | .input => input
  | .reversed => rev
  | .output => out

private def cvqcPrivate10_live (l : cvqcPrivate10_Label) (input rev : Str) : cvqcPrivate10_Config := cfg l (cvqcPrivate10_store input rev [])
private def cvqcPrivate10_final (out : Str) : cvqcPrivate10_Config := ⟨none,none,cvqcPrivate10_store [] [] out⟩

private theorem cvqcPrivate10_deposit_writes (s input out : Str) :
    deposit (cvqcPrivate10_writes s) (cvqcPrivate10_store input out []) = cvqcPrivate10_store input (s.reverse ++ out) [] := by
  induction s generalizing out with
  | nil => rfl
  | cons b s ih =>
    have h : Function.update (cvqcPrivate10_store input out []) cvqcPrivate10_Stack.reversed (b::out) = cvqcPrivate10_store input (b::out) [] := by
      funext k
      cases k <;> rfl
    change deposit (cvqcPrivate10_writes s) (Function.update (cvqcPrivate10_store input out []) cvqcPrivate10_Stack.reversed (b::out)) = _
    rw [h,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem cvqcPrivate10_repeatedWrites (n : ℕ) :
    (List.replicate n (cvqcPrivate10_writes [true,true])).flatten = cvqcPrivate10_writes (cvqcPrivate10_frameBody (unary n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.flatten_cons,unary,cvqcPrivate10_frameBody,List.flatMap_cons,
      cvqcPrivate10_writes,List.map_append,List.map_cons,List.map_nil] using
      congrArg (fun ws => cvqcPrivate10_writes [true,true] ++ ws) ih

private def cvqcPrivate10_tagRun (tag : Bool) (input out : Str) :
    cvqcPrivate10_Run (cvqcPrivate10_live .tag (tag::input) out) (cvqcPrivate10_live (.field (if tag then 2 else 0)) input (tag::true::out)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate10_program .tag) none (cvqcPrivate10_store (tag::input) out [])) = _
  rw [cvqcPrivate10_program,stepAux_onPop]
  change some (stepAux (write (cvqcPrivate10_writes [true,tag]) (jump (cvqcPrivate10_Label.field (if tag then 2 else 0)))) (some tag)
    (Function.update (cvqcPrivate10_store (tag::input) out []) .input input)) = _
  have h : Function.update (cvqcPrivate10_store (tag::input) out []) .input input = cvqcPrivate10_store input out [] := by
    funext k
    cases k <;> rfl
  rw [h,stepAux_write,stepAux_jump,cvqcPrivate10_deposit_writes]
  rfl

private def cvqcPrivate10_fieldRun (remaining : Fin 3) (index : ℕ) (input out : Str) :
    cvqcPrivate10_Run (cvqcPrivate10_live (.field remaining) (encNat index++input) out)
      (cvqcPrivate10_live (cvqcPrivate10_afterField remaining) input
        (((cvqcPrivate10_frameBody (encNat index)) ++ (if remaining.val = 0 then [false] else [])).reverse ++ out)) (index+1) := by
  let S := cvqcPrivate10_store (encNat index++input) out []
  have h := scanUnaryExecution cvqcPrivate10_program cvqcPrivate10_Stack.input (cvqcPrivate10_writes [true,true]) (.field remaining)
    (write (cvqcPrivate10_writes (cvqcPrivate10_terminator remaining)) (jump (cvqcPrivate10_afterField remaining))) rfl (by simp [cvqcPrivate10_writes]) S index input
    (by simp [S,cvqcPrivate10_store,encNat])
  have hInput : Function.update S .input input = cvqcPrivate10_store input out [] := by
    funext k
    cases k <;> rfl
  rw [hInput,cvqcPrivate10_repeatedWrites,cvqcPrivate10_deposit_writes,stepAux_write,stepAux_jump,cvqcPrivate10_deposit_writes] at h
  simpa [cvqcPrivate10_live,S,encNat,unary,cvqcPrivate10_terminator,cvqcPrivate10_frameBody,List.flatMap_append,List.reverse_append,List.append_assoc] using h

private def cvqcPrivate10_gateRun {n : ℕ} (g : RealInstr n) (input out : Str) :
    cvqcPrivate10_Run (cvqcPrivate10_live .tag (encodeGate g++input) out) (cvqcPrivate10_live .tag input ((selfDelim (encodeGate g)).reverse++out))
      (encodeGate g).length := by
  have h0 : cvqcPrivate10_afterField (0 : Fin 3) = .tag := by decide
  have h1 : cvqcPrivate10_afterField (1 : Fin 3) = .field 0 := by decide
  have h2 : cvqcPrivate10_afterField (2 : Fin 3) = .field 1 := by decide
  cases g with
  | h i =>
    have hA := cvqcPrivate10_fieldRun 0 i.val input (false::true::out)
    rw [h0] at hA
    have h := thenRun (cvqcPrivate10_tagRun false (encNat i.val++input) out) hA
    simpa [encodeGate,encNat,selfDelim,cvqcPrivate10_frameBody,List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.add_comm] using h
  | ccz i j k =>
    have hTag := cvqcPrivate10_tagRun true (encNat i.val++(encNat j.val++(encNat k.val++input))) out
    have hA := cvqcPrivate10_fieldRun 2 i.val (encNat j.val++(encNat k.val++input)) (true::true::out)
    rw [h2] at hA
    have hB := cvqcPrivate10_fieldRun 1 j.val (encNat k.val++input) ((cvqcPrivate10_frameBody (encNat i.val)).reverse++true::true::out)
    rw [h1] at hB
    have hC := cvqcPrivate10_fieldRun 0 k.val input
      ((cvqcPrivate10_frameBody (encNat j.val)).reverse++((cvqcPrivate10_frameBody (encNat i.val)).reverse++true::true::out))
    rw [h0] at hC
    have h2Zero : (2 : Fin 3).val ≠ 0 := by decide
    have h1Zero : (1 : Fin 3).val ≠ 0 := by decide
    simp only [if_neg h2Zero,if_neg h1Zero,List.append_nil] at hA hB
    have h := thenRun (thenRun (thenRun hTag hA) hB) hC
    have hLen : 1+(i.val+1)+(j.val+1)+(k.val+1) = (encodeGate (.ccz i j k)).length := by
      simp [encodeGate,encNat]
      omega
    rw [hLen] at h
    simpa [encodeGate,cvqcPrivate10_frameBody,selfDelim,List.flatMap_cons,List.flatMap_append,List.reverse_append,List.append_assoc] using h

private def cvqcPrivate10_wordRun {n : ℕ} (word : List (RealInstr n)) (out : Str) :
    cvqcPrivate10_Run (cvqcPrivate10_live .tag (encodeWord word) out) (cvqcPrivate10_live .tag [] ((tup (word.map encodeGate)).reverse++out))
      (encodeWord word).length := by
  induction word generalizing out with
  | nil => exact EvalsToInTime.refl _ _
  | cons g rest ih =>
    have h := thenRun (cvqcPrivate10_gateRun g (encodeWord rest) out) (ih ((selfDelim (encodeGate g)).reverse++out))
    simpa only [encodeWord,tup,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc,
      List.length_append] using h

private def cvqcPrivate10_finishRun (out : Str) : cvqcPrivate10_Run (cvqcPrivate10_live .finish [] out.reverse) (cvqcPrivate10_final out) (out.length+1) := by
  let S := cvqcPrivate10_store [] out.reverse []
  have h := transferExecution cvqcPrivate10_program cvqcPrivate10_Stack.reversed cvqcPrivate10_Stack.output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) .output
      ((S .reversed).reverse++S .output) = cvqcPrivate10_store [] [] out := by
    funext k
    cases k <;> simp [S,cvqcPrivate10_store]
  rw [hStore] at h
  rw [show stepAux (.halt : Stmt cvqcPrivate10_Stack cvqcPrivate10_Label) none (cvqcPrivate10_store [] [] out) = cvqcPrivate10_final out from rfl] at h
  simpa only [S,cvqcPrivate10_store,List.length_reverse,cvqcPrivate10_live] using h

private theorem cvqcPrivate10_framedLength {n : ℕ} (word : List (RealInstr n)) :
    (tup (word.map encodeGate)).length ≤ 3*(encodeWord word).length := by
  induction word with
  | nil => rfl
  | cons g rest ih =>
    have hG : 0 < (encodeGate g).length := by cases g <;> simp [encodeGate]
    simp only [tup,List.map_cons,List.flatMap_cons,List.length_append,selfDelim_length,encodeWord] at ih ⊢
    omega

/-- Turn the literal compiled H/CCZ word into records with one self-delimiting
field per full instruction, preserving its type and original operands. -/
theorem gateRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (RealInstr n)), f (encodeWord word) = tup (word.map encodeGate) := by
  let D := Σ n : ℕ, List (RealInstr n)
  let input : D → Str := fun d => encodeWord d.2
  let output : D → Str := fun d => tup (d.2.map encodeGate)
  have hClock (d : D) :
      ∃ t ≤ ((input d).length+2)^2, ∃ c : cvqcPrivate10_Config,
        (flip bind (TM2.step cvqcPrivate10_program))^[t+1] (some (cvqcPrivate10_live .tag (input d) [])) = some c ∧
          c.l = none ∧ c.stk .output = output d := by
    have hEnd : cvqcPrivate10_Run (cvqcPrivate10_live .tag [] (output d).reverse) (cvqcPrivate10_live .finish [] (output d).reverse) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate10_program .tag) none _) = _
      rw [cvqcPrivate10_program,stepAux_onPop]
      rfl
    have hAll : cvqcPrivate10_Run (cvqcPrivate10_live .tag (input d) []) (cvqcPrivate10_live .tag [] (output d).reverse) (input d).length := by
      simpa only [List.append_nil] using cvqcPrivate10_wordRun d.2 []
    have h := thenRun (thenRun hAll hEnd) (cvqcPrivate10_finishRun (output d))
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hb := h.steps_le_m
    rw [ht] at hb
    have hLen : (output d).length ≤ 3*(input d).length := cvqcPrivate10_framedLength d.2
    have hLimit : t ≤ 4*(input d).length+2 := by omega
    have hTime : 4*(input d).length+2 ≤ ((input d).length+2)^2 := by nlinarith
    exact ⟨t,hLimit.trans hTime,cvqcPrivate10_final (output d),he,rfl,rfl⟩
  obtain ⟨parse,hParse,hp⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate10_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate10_program .tag 2 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate10_Stack => ([] : Str)) .input (input d) = cvqcPrivate10_store (input d) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,hInit,cvqcPrivate10_live,cfg] using hClock d)
  exact ⟨parse,hParse,fun n word => hp ⟨n,word⟩⟩

end QSampVerif.PhysicalEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPublicContinuation


set_option autoImplicit false

namespace QSampVerif.NativePacket.FixedPacketTest

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate11_publicAppend_run {m : ℕ} (a b : Layered m) (φ : QState m) :
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append

private def cvqcPrivate11_publicReplyBits (reply : Str) : Qubits reply.length := fun i => reply.getD i.val false

private def cvqcPrivate11_publicReported {n : ℕ} (T : FixedPacketTest n) (K C : ℕ) (reply : Str) :
    Qubits (T.replyWires K C reply).length :=
  fun i => reply.getD i.val false

variable {n : ℕ}
variable (T : FixedPacketTest n) (K C : ℕ)
variable (cont : Layered (T.dataSize K C)) (observed : Fin (T.dataSize K C))

/-- After the original response, the continuation may still read the
opaque encryption key, the challenge ciphertext, and the framed packet.
The prover's response has already been performed on its original wires. -/
def publicDecisionRound (reply : Str) : RoundStep (T.proverSize K C reply) :=
  let place := coreWire (T.dataSize K C) reply.length
  { T.decisionRound K C reply with
    circ := singletonLayers (Steane.embedCircuit place (responseAny T.first K C ++ cont))
    outW := [place observed] }

def publicCpaProver (reply : Str) : Prover :=
  ⟨T.proverSize K C reply, [T.initialRound K C reply, T.publicDecisionRound K C cont observed reply]⟩

theorem publicCpaProver_valid (reply : Str) : (T.publicCpaProver K C cont observed reply).Valid := by
  intro s hs
  change s ∈ [T.initialRound K C reply, T.publicDecisionRound K C cont observed reply] at hs
  rcases List.mem_cons.mp hs with h | h
  · subst s
    exact T.cpaProver_valid K C reply _ (List.mem_cons_self)
  · have h' := List.mem_singleton.mp h
    subst s
    have hInput := (T.cpaProver_valid K C reply (T.decisionRound K C reply)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1
    exact ⟨hInput,List.nodup_singleton _,singletonLayers_layerOk _⟩

/-- Born readout for the actual full public-packet experiment on one
encryption key and challenge ciphertext. -/
noncomputable def publicPacketValue (ek ct : Str) : ℝ :=
  let k := T.first.inW.length
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C k) (initial K C k ek ct) (fun i => msg.getD i.val false)
  let incoming := runLayered T.prepare (zeroState n)
  let ψ := runLayered T.first.circ (loadX T.first.inW msg incoming)
  ∑ x : Qubits (T.dataSize K C), if x observed then ‖runLayered cont (withPacket ψ bank) x‖ ^ 2 else 0

theorem publicDecisionRound_run (reply ek ct : Str) (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let φ := runLayered T.prepare (zeroState n)
    finalResponseOne (T.publicDecisionRound K C cont observed reply) ct
      (withPacket (withPacket φ (initial K C T.first.inW.length ek [])) (cvqcPrivate11_publicReplyBits reply)) =
      T.publicPacketValue K C cont observed ek ct := by
  let inW := ((cipherWires K C T.first.inW.length).map (packetWire n (T.packetSize K C))).map
    (coreWire (T.dataSize K C) reply.length)
  let code := singletonLayers (Steane.embedCircuit (coreWire (T.dataSize K C) reply.length) (responseAny T.first K C ++ cont))
  change finalResponseOne ⟨inW,code,[coreWire (T.dataSize K C) reply.length observed]⟩ ct _ = _
  dsimp only [inW,code]
  rw [finalResponseOne_singleton,singletonLayers_run,withPacket_load_core,withPacket_load,initial_add_cipher,withPacket_embed]
  let d := T.dataSize K C
  let φ := runLayered T.prepare (zeroState n)
  let a := initial K C T.first.inW.length ek ct
  change (∑ x : Qubits (d + reply.length), if (x ∘ coreWire d reply.length) observed then
    ‖withPacket (runLayered (responseAny T.first K C ++ cont) (withPacket φ a)) (cvqcPrivate11_publicReplyBits reply) x‖ ^ 2 else 0) = _
  rw [withPacket_event _ _ (fun x : Qubits d => x observed),cvqcPrivate11_publicAppend_run]
  have h := responseAny_run T.first φ ek ct hK hC
  dsimp only at h
  rw [h]
  rfl

theorem publicCpaProver_packetValue (reply ek ct : Str) (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let s := T.initialRound K C reply
    let t := T.publicDecisionRound K C cont observed reply
    (∑ a : Qubits s.outW.length, finalResponseOne t ct
      (project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState (T.proverSize K C reply)))))) =
        T.publicPacketValue K C cont observed ek ct := by
  classical
  let φ := withPacket (runLayered T.prepare (zeroState n)) (initial K C T.first.inW.length ek [])
  let t := T.publicDecisionRound K C cont observed reply
  dsimp only
  rw [T.initialRound_run K C reply ek]
  change (∑ a : Qubits (T.replyWires K C reply).length,
    finalResponseOne t ct (project (T.replyWires K C reply) a (withPacket φ (cvqcPrivate11_publicReplyBits reply)))) = _
  rw [Finset.sum_eq_single (T.cvqcPrivate11_publicReported K C reply)]
  · rw [show project (T.replyWires K C reply) (T.cvqcPrivate11_publicReported K C reply) (withPacket φ (cvqcPrivate11_publicReplyBits reply)) = _ from
      (project_fixedPacket (p := reply.length) φ reply (T.cvqcPrivate11_publicReported K C reply)).trans (if_pos rfl)]
    exact T.publicDecisionRound_run K C cont observed reply ek ct hK hC
  · intro a _ ha
    rw [show project (T.replyWires K C reply) a (withPacket φ (cvqcPrivate11_publicReplyBits reply)) = 0 from
      (project_fixedPacket (p := reply.length) φ reply a).trans (if_neg ha)]
    exact finalResponseOne_zero_input t ct
  · simp

theorem publicCpaProver_size_le (reply : Str) :
    (T.publicCpaProver K C cont observed reply).size ≤
      2 * T.proverSize K C reply + 2 * (K + C) + reply.length +
        numInstr T.prepare + numInstr cont + numInstr (responseAny T.first K C) + 1 := by
  have hSize := T.cpaProver_size_le K C reply
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  let original := T.decisionRound K C reply
  let altered := T.publicDecisionRound K C cont observed reply
  have hCirc : numInstr altered.circ + numInstr T.effect = numInstr original.circ + numInstr cont := by
    let place := coreWire (T.dataSize K C) reply.length
    let base := responseAny T.first K C
    let effect := Steane.embedCircuit (coreWire n (T.packetSize K C)) T.effect
    change numInstr (singletonLayers (Steane.embedCircuit place (base ++ cont))) + numInstr T.effect =
      numInstr (singletonLayers (Steane.embedCircuit place (base ++ effect))) + numInstr cont
    simp only [singletonLayers_numInstr,hApp,NativeRoutedLookup.embedCircuit_numInstr,effect]
    omega
  have hSizes : (T.publicCpaProver K C cont observed reply).size + numInstr T.effect =
      (T.cpaProver K C reply).size + numInstr cont := by
    change _ = (⟨T.proverSize K C reply,[T.initialRound K C reply,original]⟩ : Prover).size + _
    change (⟨T.proverSize K C reply,[T.initialRound K C reply,altered]⟩ : Prover).size + _ = _
    have hi : altered.inW = original.inW := rfl
    have ho : altered.outW.length = original.outW.length := rfl
    simp only [Prover.size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hi,ho]
    omega
  omega

noncomputable def publicEncryptedPacketValue (S : QFHEScheme) (κ L ℓ : ℕ) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      T.publicPacketValue K C cont observed keys.2 (S.enc κ keys.1 q (List.ofFn e))

theorem publicCpaProver_accept (S : QFHEScheme) (κ L ℓ : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ) (b : Bool)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C) :
    cpaAccept S κ L (T.publicCpaProver K C cont observed (true :: q false ++ q true)) b =
      T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q b) := by
  let reply := true :: q false ++ q true
  let s := T.initialRound K C reply
  let t := T.publicDecisionRound K C cont observed reply
  change cpaAccept S κ L ⟨T.proverSize K C reply, [s,t]⟩ b = _
  rw [cpaAccept_eq_chosenQuestionAccept S κ L ℓ s t (fun _ => q) (T.initialRound_sends K C q) (fun _ => hLen)]
  unfold chosenQuestionAccept publicEncryptedPacketValue
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let keys := S.gen κ L (List.ofFn g)
  let φ := runLayered s.circ (loadX s.inW (padEnc keys.2) (zeroState (T.proverSize K C reply)))
  let weight : ℝ := ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  let ct (e : Qubits (S.encCoins κ ℓ)) := S.enc κ keys.1 (q b) (List.ofFn e)
  change (∑ a : Qubits s.outW.length, weight * ∑ e, finalResponseOne t (ct e) (project s.outW a φ)) =
    weight * ∑ e, T.publicPacketValue K C cont observed keys.2 (ct e)
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ =>
    T.publicCpaProver_packetValue K C cont observed reply keys.2 (ct e) (hCap g e).1 (hCap g e).2

/-- IND-CPA bounds a common native continuation which may depend on the
entire opaque public packet of the challenge. -/
theorem publicEncryptedPacketValue_hiding (S : QFHEScheme) (κ L ℓ : ℕ) (q : Bool → Str)
    (hLen : ∀ b, (q b).length = ℓ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : ((T.publicCpaProver K C cont observed (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q false) -
      T.publicEncryptedPacketValue K C cont observed S κ L ℓ (q true)| ≤ η := by
  rw [← T.publicCpaProver_accept K C cont observed S κ L ℓ q hLen false (hCap false),
    ← T.publicCpaProver_accept K C cont observed S κ L ℓ q hLen true (hCap true)]
  exact hSecure _ (T.publicCpaProver_valid K C cont observed _) hSize

end QSampVerif.NativePacket.FixedPacketTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptivePathJoin


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Chronological endpoint of a fixed number of rounds. -/
private def cvqcPrivate12_pathEnd (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => cvqcPrivate12_pathEnd (i+1) k

private theorem cvqcPrivate12_pathEnd_eq (i k : ℕ) : cvqcPrivate12_pathEnd i k = i+k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [cvqcPrivate12_pathEnd,ih]; omega

private def cvqcPrivate12_joinPaths (P : Prover) (tail : ℕ) : ∀ (i k : ℕ),
    Path P i k → Path P (cvqcPrivate12_pathEnd i k) tail → Path P i (tail+k)
  | _,0,_,q => q
  | i,k+1,(a,rest),q => (a,cvqcPrivate12_joinPaths P tail (i+1) k rest q)

/-- Join a fixed prefix report path and a chronological suffix into a
single actual path of the same prover. -/
def appendPath (P : Prover) (i k m : ℕ) (left : Path P i k) (right : Path P (i+k) m) : Path P i (k+m) :=
  (Nat.add_comm m k) ▸ cvqcPrivate12_joinPaths P m i k left ((cvqcPrivate12_pathEnd_eq i k).symm ▸ right)

private def cvqcPrivate12_joinPathsEquiv (P : Prover) (tail : ℕ) : (i k : ℕ) →
    Path P i k × Path P (cvqcPrivate12_pathEnd i k) tail ≃ Path P i (tail+k)
  | i,0 => by
    change Unit × Path P i tail ≃ Path P i tail
    exact Equiv.uniqueProd _ _
  | i,k+1 => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (cvqcPrivate12_joinPathsEquiv P tail (i+1) k))

private theorem cvqcPrivate12_joinPathsEquiv_apply (P : Prover) (m i k : ℕ) (a : Path P i k) (b : Path P (cvqcPrivate12_pathEnd i k) m) :
    cvqcPrivate12_joinPathsEquiv P m i k (a,b) = cvqcPrivate12_joinPaths P m i k a b := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,t⟩ := a
    change (x,cvqcPrivate12_joinPathsEquiv P m (i+1) k (t,b)) = (x,cvqcPrivate12_joinPaths P m (i+1) k t b)
    exact congrArg (fun r => (x,r)) (ih (i+1) t b)

/-- An original chronological prefix and suffix form a bijection onto
all paths of the combined physical window. The join keeps every raw
reply at its original prover step. -/
def appendPathEquiv (P : Prover) (i k m : ℕ) : Path P i k × Path P (i+k) m ≃ Path P i (k+m) :=
  (((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => Path P j m) (cvqcPrivate12_pathEnd_eq i k).symm))).trans
    (cvqcPrivate12_joinPathsEquiv P m i k)).trans (Equiv.cast (congrArg (Path P i) (Nat.add_comm m k)))

private theorem cvqcPrivate12_castPathStart {P : Prover} {i j k : ℕ} (h : i = j) (p : Path P i k) :
    Equiv.cast (congrArg (fun t => Path P t k) h) p = h ▸ p := by
  subst j
  rfl

private theorem cvqcPrivate12_castPathCount {P : Prover} {i k m : ℕ} (h : k = m) (p : Path P i k) :
    Equiv.cast (congrArg (Path P i) h) p = h ▸ p := by
  subst m
  rfl

@[simp]
theorem appendPathEquiv_apply (P : Prover) (i k m : ℕ) (a : Path P i k) (b : Path P (i+k) m) :
    appendPathEquiv P i k m (a,b) = appendPath P i k m a b := by
  let endPath := Equiv.cast (congrArg (fun j => Path P j m) (cvqcPrivate12_pathEnd_eq i k).symm) b
  change Equiv.cast (congrArg (Path P i) (Nat.add_comm m k)) (cvqcPrivate12_joinPathsEquiv P m i k (a,endPath)) = _
  rw [cvqcPrivate12_joinPathsEquiv_apply,cvqcPrivate12_castPathCount]
  unfold appendPath endPath
  rw [cvqcPrivate12_castPathStart]

private theorem cvqcPrivate12_joinPaths_head {P : Prover} (m : ℕ) (i k : ℕ)
    {a b : Path P i k} {c d : Path P (cvqcPrivate12_pathEnd i k) m}
    (h : cvqcPrivate12_joinPaths P m i k a c = cvqcPrivate12_joinPaths P m i k b d) : a = b := by
  induction k generalizing i with
  | zero => cases a; cases b; rfl
  | succ k ih =>
    obtain ⟨ao,ar⟩ := a
    obtain ⟨bo,br⟩ := b
    change (ao,cvqcPrivate12_joinPaths P m (i+1) k ar c) = (bo,cvqcPrivate12_joinPaths P m (i+1) k br d) at h
    have hf : ao = bo := congrArg (fun p : Outcome P.steps[i]? × Path P (i+1) (m+k) => p.1) h
    have ht := congrArg (fun p : Outcome P.steps[i]? × Path P (i+1) (m+k) => p.2) h
    exact Prod.ext hf (ih _ ht)

theorem appendPath_head {P : Prover} {i k m : ℕ}
    {a b : Path P i k} {c d : Path P (i+k) m} (h : appendPath P i k m a c = appendPath P i k m b d) : a = b := by
  unfold appendPath at h
  have strip {u w : ℕ} (he : u = w) {x y : Path P i u}
      (hs : (he ▸ x : Path P i w) = (he ▸ y : Path P i w)) : x = y := by cases he; exact hs
  exact cvqcPrivate12_joinPaths_head m i k (strip (Nat.add_comm m k) h)

private theorem cvqcPrivate12_adaptivePath_joinPaths (P : Prover) (next : Transcript → Str) (m : ℕ) (i k : ℕ)
    (a : Path P i k) (b : Path P (cvqcPrivate12_pathEnd i k) m) (past : Transcript) (state : QState P.n) :
    let cut := adaptivePath P next i k a past state
    adaptivePath P next i (m+k) (cvqcPrivate12_joinPaths P m i k a b) past state =
      adaptivePath P next (cvqcPrivate12_pathEnd i k) m b cut.1 cut.2 := by
  induction k generalizing i past state with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,rest⟩ := a
    exact ih (i+1) rest b _ _

/-- Joining two actual paths preserves the unnormalized projected
state and every adaptive message at their original clocks. -/
theorem adaptivePath_appendPath (P : Prover) (next : Transcript → Str) (i k m : ℕ)
    (a : Path P i k) (b : Path P (i+k) m) (past : Transcript) (state : QState P.n) :
    let cut := adaptivePath P next i k a past state
    adaptivePath P next i (k+m) (appendPath P i k m a b) past state =
      adaptivePath P next (i+k) m b cut.1 cut.2 := by
  intro cut
  have he := cvqcPrivate12_adaptivePath_joinPaths P next m i k a ((cvqcPrivate12_pathEnd_eq i k).symm ▸ b) past state
  have hDuration (u w : ℕ) (h : u = w) (path : Path P i u) :
      adaptivePath P next i w (h ▸ path) past state = adaptivePath P next i u path past state := by cases h; rfl
  have hStart (u w : ℕ) (h : u = w) (path : Path P u m) :
      adaptivePath P next u m path cut.1 cut.2 = adaptivePath P next w m (h ▸ path) cut.1 cut.2 := by cases h; rfl
  have hTail : adaptivePath P next (cvqcPrivate12_pathEnd i k) m ((cvqcPrivate12_pathEnd_eq i k).symm ▸ b) cut.1 cut.2 =
      adaptivePath P next (i+k) m b cut.1 cut.2 := (hStart _ _ (cvqcPrivate12_pathEnd_eq i k).symm b).symm
  exact (hDuration _ _ (Nat.add_comm m k) _).trans (he.trans hTail)

private theorem cvqcPrivate12_adaptiveRecords_joinPaths (P : Prover) (next : Transcript → Str) (m i k : ℕ)
    (a : Path P i k) (b : Path P (cvqcPrivate12_pathEnd i k) m) (past : Transcript) :
    let headRecords := adaptiveRecords P next i k a past
    adaptiveRecords P next i (m+k) (cvqcPrivate12_joinPaths P m i k a b) past =
      headRecords ++ adaptiveRecords P next (cvqcPrivate12_pathEnd i k) m b (past ++ headRecords.map Prod.snd) := by
  induction k generalizing i past with
  | zero => simp [cvqcPrivate12_joinPaths,adaptiveRecords,cvqcPrivate12_pathEnd]
  | succ k ih =>
    obtain ⟨x,rest⟩ := a
    change Path P (cvqcPrivate12_pathEnd (i+1) k) m at b
    let row := (next past,reply P.steps[i]? x)
    let headRecords := adaptiveRecords P next (i+1) k rest (past++[row])
    change (P.steps[i]?,row) :: adaptiveRecords P next (i+1) (m+k) (cvqcPrivate12_joinPaths P m (i+1) k rest b) (past++[row]) =
      (P.steps[i]?,row) :: (headRecords ++ adaptiveRecords P next (cvqcPrivate12_pathEnd (i+1) k) m b
        (past ++ (row :: headRecords.map Prod.snd)))
    have h := congrArg (List.cons (P.steps[i]?,row)) (ih (i+1) rest b (past++[row]))
    simpa only [List.append_assoc,List.singleton_append] using h

/-- The complete native step, message, and raw reply records factor
at the exact chronological join of two original paths. -/
theorem adaptiveRecords_appendPath (P : Prover) (next : Transcript → Str) (i k m : ℕ)
    (a : Path P i k) (b : Path P (i+k) m) (past : Transcript) :
    let headRecords := adaptiveRecords P next i k a past
    adaptiveRecords P next i (k+m) (appendPath P i k m a b) past =
      headRecords ++ adaptiveRecords P next (i+k) m b (past ++ headRecords.map Prod.snd) := by
  intro headRecords
  have he := cvqcPrivate12_adaptiveRecords_joinPaths P next m i k a ((cvqcPrivate12_pathEnd_eq i k).symm ▸ b) past
  have hDuration (u w : ℕ) (h : u = w) (path : Path P i u) :
      adaptiveRecords P next i w (h ▸ path) past = adaptiveRecords P next i u path past := by cases h; rfl
  have hStart (u w : ℕ) (h : u = w) (path : Path P u m) :
      adaptiveRecords P next u m path (past ++ headRecords.map Prod.snd) =
        adaptiveRecords P next w m (h ▸ path) (past ++ headRecords.map Prod.snd) := by cases h; rfl
  have hTail : adaptiveRecords P next (cvqcPrivate12_pathEnd i k) m ((cvqcPrivate12_pathEnd_eq i k).symm ▸ b) (past ++ headRecords.map Prod.snd) =
      adaptiveRecords P next (i+k) m b (past ++ headRecords.map Prod.snd) := (hStart _ _ (cvqcPrivate12_pathEnd_eq i k).symm b).symm
  exact (hDuration _ _ (Nat.add_comm m k) _).trans (he.trans (congrArg (headRecords ++ ·) hTail))

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Fixing the complete native outcome word fixes the literal prover
replies, including the unused bits, under either verifier callback. -/
theorem adaptiveRecords_raw_eq (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past past' : Transcript) :
    (adaptiveRecords P left i k a past).map (Prod.snd ∘ Prod.snd) =
      (adaptiveRecords P right i k a past').map (Prod.snd ∘ Prod.snd) := by
  induction k generalizing i past past' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    rw [adaptiveRecords,adaptiveRecords,List.map_cons,List.map_cons]
    exact congrArg (List.cons (reply P.steps[i]? a)) (ih (i+1) tail _ _)

/-- A public policy that agrees at equal absolute clocks gives identical
appended records across different original prefix transcripts. -/
theorem adaptiveRecords_eq_of_length (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past past' : Transcript)
    (hLength : past.length = past'.length)
    (hNext : ∀ u v : Transcript, u.length = v.length → left u = right v) :
    adaptiveRecords P left i k a past = adaptiveRecords P right i k a past' := by
  induction k generalizing i past past' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    rw [adaptiveRecords,adaptiveRecords]
    have hMsg := hNext past past' hLength
    have hTail := ih (i+1) tail (past++[(left past,reply P.steps[i]? a)])
      (past'++[(right past',reply P.steps[i]? a)]) (by simp only [List.length_append,List.length_singleton,hLength])
    exact congrArg₂ List.cons (congrArg (fun m => (P.steps[i]?,m,reply P.steps[i]? a)) hMsg) hTail

/-- If two verifier callbacks agree on the prefixes of one fixed
complete native path, they induce the same complete records there. -/
theorem adaptiveRecords_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) :
    let records := adaptiveRecords P left i k a past
    let full := past ++ records.map Prod.snd
    (∀ j < k, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    adaptiveRecords P left i k a past = adaptiveRecords P right i k a past := by
  induction k generalizing i past with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    intro records full hNext
    let pastL := past ++ [(left past,reply P.steps[i]? a)]
    have hFull : full = pastL ++ (adaptiveRecords P left (i+1) k tail pastL).map Prod.snd := by
      simp only [full,records,adaptiveRecords,List.map_cons,pastL,List.append_assoc,List.singleton_append]
    have hHead : left past = right past := by
      have h := hNext 0 (Nat.zero_lt_succ k)
      change left ((past ++ records.map Prod.snd).take (past.length+0)) = _ at h
      simpa only [full,Nat.add_zero,List.take_append_length] using h
    have hTail := ih (i+1) tail pastL (by
      intro j hj
      have h := hNext (j+1) (Nat.succ_lt_succ hj)
      have hLen : pastL.length+j = past.length+(j+1) := by simp [pastL]; omega
      rwa [hFull,← hLen] at h)
    rw [adaptiveRecords,adaptiveRecords]
    change (P.steps[i]?,left past,reply P.steps[i]? a) :: adaptiveRecords P left (i+1) k tail pastL = _
    rw [hTail]
    rw [show past ++ [(right past,reply P.steps[i]? a)] = pastL from by rw [← hHead]]
    exact congrArg (fun msg => (P.steps[i]?,msg,reply P.steps[i]? a) ::
      adaptiveRecords P right (i+1) k tail pastL) hHead

/-- Matching the literal verifier commands along the fixed path also
preserves its physical born state for any initial amplitude. -/
theorem adaptivePath_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) (ψ : QState P.n) :
    let full := past ++ (adaptiveRecords P left i k a past).map Prod.snd
    (∀ j < k, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    adaptivePath P left i k a past ψ = adaptivePath P right i k a past ψ := by
  intro full hNext
  simp only [adaptivePath_eq_replay,adaptiveRecords_eq_of_prefixCommand P left right i k a past hNext]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteNativeSignedOutput


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Encode the finite terminal alphabet into the verifier's string output.
All other strings have zero accepted mass. -/
noncomputable def finiteNativeOutput {O : Type*} [Fintype O]
    (encode : O ↪ Str) (mass : O → ℝ) (s : Str) : ℝ :=
  ∑ o, if encode o = s then mass o else 0

theorem finiteNativeOutput_encode {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ) (o : O) :
    finiteNativeOutput encode mass (encode o) = mass o := by
  classical
  unfold finiteNativeOutput
  rw [Finset.sum_eq_single o]
  · simp
  · intro i _ hi
    exact if_neg (fun he => hi (encode.injective he))
  · simp

private theorem cvqcPrivate14_finiteNativeOutput_outside {O : Type*} [Fintype O] (encode : O ↪ Str)
    (mass : O → ℝ) (s : Str) (hs : s ∉ Finset.univ.map encode) :
    finiteNativeOutput encode mass s = 0 := by
  unfold finiteNativeOutput
  apply Finset.sum_eq_zero
  intro o _
  apply if_neg
  intro he
  exact hs (Finset.mem_map.mpr ⟨o, Finset.mem_univ o, he⟩)

theorem finiteNativeOutput_hasSum {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ) :
    HasSum (finiteNativeOutput encode mass) (∑ o, mass o) := by
  have h : HasSum (finiteNativeOutput encode mass)
      (∑ s ∈ Finset.univ.map encode, finiteNativeOutput encode mass s) :=
    hasSum_sum_of_ne_finset_zero (fun s hs => cvqcPrivate14_finiteNativeOutput_outside encode mass s hs)
  simpa only [Finset.sum_map, finiteNativeOutput_encode] using h

theorem finiteNativeOutput_nonneg {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ)
    (hMass : ∀ o, 0 ≤ mass o) (s : Str) : 0 ≤ finiteNativeOutput encode mass s := by
  unfold finiteNativeOutput
  exact Finset.sum_nonneg fun o _ => by split_ifs; exact hMass o; exact le_rfl

/-- Taking the real part of the signed output cannot enlarge the
centered error for a real target law. -/
theorem acceptedL1_centerAccepted_ofReal_re_le {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  unfold acceptedL1
  refine Finset.sum_le_sum fun o _ => ?_
  let q (i : O) : ℂ := target i
  have h : centerAccepted q (fun i => ((Y i).re : ℂ)) o = ((centerAccepted q Y o).re : ℂ) := by
    change (↑(Y o).re - (∑ i, ((Y i).re : ℂ)) * (target o : ℂ)) =
      ((Y o - (∑ i, Y i) * (target o : ℂ)).re : ℂ)
    simp only [Complex.ofReal_sum,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]
  change ‖centerAccepted q (fun i => ((Y i).re : ℂ)) o‖ ≤ ‖centerAccepted q Y o‖
  rw [h,Complex.norm_real]
  exact Complex.abs_re_le_norm _

/-- Take real output probabilities after all signed cross terms are summed.
This cannot enlarge the finite absolute error and preserves the exact total
needed by the string-level acceptance comparison. -/
theorem finiteNativeOutput_centered_le {O : Type*} [Fintype O] (encode : O ↪ Str)
    (target : O → ℝ) (Y : O → ℂ) :
    let Q := finiteNativeOutput encode target
    let Z := finiteNativeOutput encode (fun o => (Y o).re)
    (∑' s, |Z s - (∑' t, Z t) * Q s|) ≤ acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  dsimp only
  let Q := finiteNativeOutput encode target
  let Z := finiteNativeOutput encode (fun o => (Y o).re)
  change (∑' s, |Z s - (∑' t, Z t) * Q s|) ≤ _
  rw [(finiteNativeOutput_hasSum encode _).tsum_eq]
  rw [tsum_eq_sum (s := Finset.univ.map encode)]
  · rw [Finset.sum_map]
    simp only [Q, Z, finiteNativeOutput_encode, acceptedL1]
    apply Finset.sum_le_sum
    intro o _
    have h : (centerAccepted (fun j => (target j : ℂ)) Y o).re =
        (Y o).re - (∑ j, (Y j).re) * target o := by
      change (Y o - (∑ j, Y j) * (target o : ℂ)).re = _
      simp [Complex.sub_re, Complex.mul_re, Complex.re_sum]
    rw [← h]
    exact Complex.abs_re_le_norm _
  · intro s hs
    change |finiteNativeOutput encode (fun o => (Y o).re) s -
      (∑ o, (Y o).re) * finiteNativeOutput encode target s| = 0
    rw [cvqcPrivate14_finiteNativeOutput_outside encode _ s hs, cvqcPrivate14_finiteNativeOutput_outside encode _ s hs, mul_zero,
      sub_zero, abs_zero]

/-- A finite factorizable signed output can be used directly in the final
accept-or-resample indistinguishability calculation. -/
theorem advantage_le_of_finite_native_output {O : Type*} [Fintype O] (encode : O ↪ Str)
    (D : QDistinguisher) (actual : Option Str → ℝ) (hActual : HasSum actual 1)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (Y : O → ℂ) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => actual (some s) - finiteNativeOutput encode (fun o => (Y o).re) s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher
      (fun s => actual (some s) - finiteNativeOutput encode (fun o => (Y o).re) s)| ≤ εsrc)
    (hNative : acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤ εnat) :
    advantage D actual (sampleOrRejectLaw (finiteNativeOutput encode target) (actual none)) ≤ 2 * εsrc + εnat := by
  have hQ : HasSum (finiteNativeOutput encode target) 1 := hNorm ▸ finiteNativeOutput_hasSum encode target
  exact advantage_le_compiled_of_signed_output D actual hActual _ _ hQ
    (finiteNativeOutput_nonneg encode target hTarget) (finiteNativeOutput_hasSum encode _).summable
    εsrc εnat hDirect hFlag ((finiteNativeOutput_centered_le encode target Y).trans hNative)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveAcceptedCounterfactual


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- A fixed accepted original history can be computed with another
command function if both callbacks agree on every accepted prefix.
The rejected histories give zero on both sides. -/
theorem adaptivePath_accepted_eq_of_prefixCommand {M : Type*} [Zero M] (P : Prover)
    (left right : Transcript → Str) (i k : ℕ) (a : Path P i k) (past : Transcript)
    (ψ : QState P.n) (accept : Transcript → Prop) (value : Transcript × QState P.n → M) :
    let l := adaptivePath P left i k a past ψ
    let r := adaptivePath P right i k a past ψ
    (accept l.1 → ∀ j < k, left (l.1.take (past.length+j)) = right (l.1.take (past.length+j))) →
    (accept r.1 → ∀ j < k, left (r.1.take (past.length+j)) = right (r.1.take (past.length+j))) →
    (if accept l.1 then value l else 0) = if accept r.1 then value r else 0 := by
  intro l r hL hR
  have hHist (next : Transcript → Str) :
      (adaptivePath P next i k a past ψ).1 = past ++ (adaptiveRecords P next i k a past).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next i k a past ψ)
  by_cases hl : accept l.1
  · have hEq : l = r := adaptivePath_eq_of_prefixCommand P left right i k a past ψ (by
      intro j hj
      rw [← hHist left]
      exact hL hl j hj)
    rw [hEq]
  · by_cases hr : accept r.1
    · have hEq : r = l := adaptivePath_eq_of_prefixCommand P right left i k a past ψ (by
        intro j hj
        rw [← hHist right]
        exact (hR hr j hj).symm)
      rw [hEq]
    · rw [if_neg hl,if_neg hr]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePhysicalSignedComposition


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Classical

private theorem cvqcPrivate16_centered_sum_le {O I : Type*} [Fintype O]
    (target : O → ℂ) (indices : Finset I) (rows : I → O → ℂ) :
    acceptedL1 (centerAccepted target (∑ i ∈ indices, rows i)) ≤
      ∑ i ∈ indices, acceptedL1 (centerAccepted target (rows i)) := by
  simp only [map_sum, acceptedL1, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

/-- The two source families on a signed cross term can have different
rectangular operators and Fourier labels. Sum over their common raw records
while retaining both individual reference budgets. -/
theorem nativePhysicalCenteredCrossSum_le {O I J R : Type*}
    [Fintype O] [Fintype I] [Fintype J] [Fintype R]
    (target : O → ℂ) (output : I → J → R → O → ℂ)
    (left : I → R → ℝ) (right : J → R → ℝ)
    (hLeft : ∀ i r, 0 ≤ left i r) (hRight : ∀ j r, 0 ≤ right j r)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ i j r, acceptedL1 (centerAccepted target (output i j r)) ≤
      error * Real.sqrt (left i r * right j r)) :
    acceptedL1 (centerAccepted target (∑ i, ∑ j, ∑ r, output i j r)) ≤
      error * (∑ i, Real.sqrt (∑ r, left i r)) * (∑ j, Real.sqrt (∑ r, right j r)) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ r, acceptedL1 (centerAccepted target (output i j r)) := by
      refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun j _ => cvqcPrivate16_centered_sum_le target _ _)
    _ ≤ ∑ i, ∑ j, error * (Real.sqrt (∑ r, left i r) * Real.sqrt (∑ r, right j r)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (Finset.sum_le_sum fun r _ => hCross i j r).trans ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hError
      simpa only [Real.sqrt_mul (hLeft i _)] using
        Real.sum_sqrt_mul_sqrt_le Finset.univ (hLeft i) (hRight j)
    _ = _ := by
      rw [Finset.mul_sum (s := (Finset.univ : Finset I)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- Refining by a common raw sign keeps the product of the two Fourier
reference budgets, even when their label types differ. -/
theorem nativePhysicalCrossSignBudget {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (left : S → I → ℝ) (right : S → J → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s j, 0 ≤ right s j) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ j, Real.sqrt (right s j))) ≤
      (∑ i, Real.sqrt (∑ s, left s i)) * (∑ j, Real.sqrt (∑ s, right s j)) := by
  calc
    _ = ∑ i, ∑ j, ∑ s, Real.sqrt (left s i) * Real.sqrt (right s j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset J))]
      calc
        _ = ∑ j, ∑ i, ∑ s, Real.sqrt (left s i) * Real.sqrt (right s j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, Real.sqrt (∑ s, left s i) * Real.sqrt (∑ s, right s j) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Real.sum_sqrt_mul_sqrt_le Finset.univ (fun s => hLeft s i) (fun s => hRight s j)
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

abbrev SourcePhysicalFourierIndex (j : ℕ) :=
  Σ a : Finset (Fin j), (Fin a.card → Bool) × SourcePhysicalTypeLabels a

/-- The two normalized Fourier families share only the raw sign
refinement. The complete type and character choices cost at most
`50^j` in the signed cross term. -/
theorem nativePhysicalFourierCrossSignBudget (j : ℕ)
    (left right : Bool → SourcePhysicalFourierIndex j → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s i, 0 ≤ right s i)
    (hLeftMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, left s ⟨a,v,χ⟩) ≤ 1)
    (hRightMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, right s ⟨a,v,χ⟩) ≤ 1) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ i, Real.sqrt (right s i))) ≤ (50 : ℝ)^j := by
  let length (mass : Bool → SourcePhysicalFourierIndex j → ℝ) := ∑ i, Real.sqrt (∑ s, mass s i)
  have hSquare (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (hNonneg : ∀ s i, 0 ≤ mass s i)
      (hMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
        (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, mass s ⟨a,v,χ⟩) ≤ 1) :
      length mass ^ 2 ≤ (50 : ℝ)^j := by
    unfold length
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    let ref (a : Finset (Fin j)) (v : Fin a.card → Bool) (χ : SourcePhysicalTypeLabels a) :=
      ∑ s, mass s ⟨a,v,χ⟩
    have hRef (a) (v) (χ) : 0 ≤ ref a v χ := Finset.sum_nonneg fun s _ => hNonneg s ⟨a,v,χ⟩
    have hBudget := sourcePhysicalTypeCoefficientBudget ref hRef hMass
    simpa only [Fintype.sum_prod_type, ref] using hBudget
  refine (nativePhysicalCrossSignBudget left right hLeft hRight).trans ?_
  change length left * length right ≤ _
  nlinarith [hSquare left hLeft hLeftMass, hSquare right hRight hRightMass,
    sq_nonneg (length left-length right)]

/-- Fixing the first reply at each marked site costs at most `2^j` in
the reference budget. The two Fourier arms share this same factor. -/
theorem nativePhysicalFourierCrossSignBudget_fixedReplies (j : ℕ)
    (left right : Bool → SourcePhysicalFourierIndex j → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s i, 0 ≤ right s i)
    (hLeftMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, left s ⟨a,v,χ⟩) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, right s ⟨a,v,χ⟩) ≤ (2 : ℝ)^j) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ i, Real.sqrt (right s i))) ≤ (100 : ℝ)^j := by
  let n := (2 : ℝ)^j
  have hn : 0 < n := by unfold n; positivity
  let normalize (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) (i : SourcePhysicalFourierIndex j) := mass s i / n
  have hMass (mass : Bool → SourcePhysicalFourierIndex j → ℝ)
      (bound : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
        (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, mass s ⟨a,v,χ⟩) ≤ n)
      (a : Finset (Fin j)) (v : Fin a.card → Bool) :
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, normalize mass s ⟨a,v,χ⟩) ≤ 1 := by
    simp only [normalize,← Finset.sum_div]
    exact (div_le_one₀ hn).mpr (bound a v)
  have hBudget := nativePhysicalFourierCrossSignBudget j (normalize left) (normalize right)
    (fun s i => div_nonneg (hLeft s i) hn.le) (fun s i => div_nonneg (hRight s i) hn.le)
    (hMass left hLeftMass) (hMass right hRightMass)
  have hSqrt (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) (i : SourcePhysicalFourierIndex j) :
      Real.sqrt (mass s i) = Real.sqrt n * Real.sqrt (normalize mass s i) := by
    rw [← Real.sqrt_mul hn.le]
    apply congrArg Real.sqrt
    unfold normalize
    field_simp [hn.ne']
  have hSum (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) :
      (∑ i, Real.sqrt (mass s i)) = Real.sqrt n * ∑ i, Real.sqrt (normalize mass s i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hSqrt mass s i
  calc
    _ = n * ∑ s, (∑ i, Real.sqrt (normalize left s i)) * (∑ i, Real.sqrt (normalize right s i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hSum left s, hSum right s]
      calc
        _ = (Real.sqrt n)^2 * ((∑ i, Real.sqrt (normalize left s i)) * ∑ i, Real.sqrt (normalize right s i)) := by ring
        _ = _ := by rw [Real.sq_sqrt hn.le]
    _ ≤ n * (50 : ℝ)^j := mul_le_mul_of_nonneg_left hBudget hn.le
    _ = _ := by unfold n; rw [← mul_pow]; norm_num

private theorem cvqcPrivate16_centered_smul {O : Type*} [Fintype O] (target output : O → ℂ) (c : ℂ) :
    acceptedL1 (centerAccepted target (c • output)) = ‖c‖ * acceptedL1 (centerAccepted target output) := by
  simp only [map_smul, acceptedL1, Pi.smul_apply, norm_smul, Finset.mul_sum]

/-- The conjugated source sector has the same centered error for the
real compiled output law. -/
theorem nativePhysicalCentered_conjugation {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => star (Y o))) =
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  have hSum : (∑ o, star (Y o)) = star (∑ o, Y o) :=
    (map_sum (starRingEnd ℂ) Y Finset.univ).symm
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk,hSum]
  apply Finset.sum_congr rfl
  intro o _
  have hReal : star (target o : ℂ) = (target o : ℂ) := Complex.conj_ofReal _
  calc
    _ = ‖star (Y o-(target o : ℂ)*(∑ i, Y i))‖ := by rw [star_sub,star_mul,hReal]
    _ = _ := by rw [norm_star,mul_comm (target o : ℂ)]

/-- The padded minority weight can be applied inside a raw-record sum
in either orientation sector without increasing its centered error. -/
theorem nativePhysicalCentered_phase_le {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ)
    (b : Bool) (p : ℂ) (hp : ‖p‖ ≤ 1) :
    let Z := if b then fun o => star (Y o) else Y
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (p • Z)) ≤
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  intro Z
  have hZ : acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Z) =
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
    cases b
    · rfl
    · exact nativePhysicalCentered_conjugation target Y
  rw [cvqcPrivate16_centered_smul, hZ]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp

/-- Sum the centered physical contributions of the canonical marked
families, including the original truth choices, nine-bit answer words,
majority choice and padded Pauli tape. The phase can depend on the
raw orientation sign group. -/
theorem nativePhysicalCanonicalCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℂ)
    (output : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → O → ℂ)
    (phase : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℂ)
    (weight : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hPhase : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign, ‖phase j T f b q truth answers sign‖ ≤ 1)
    (hWeight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers, (∑ sign : Bool, weight j T f b q truth answers sign) ≤ (100 : ℝ)^j)
    (hOutput : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j → ∀ f b q truth answers sign,
      acceptedL1 (centerAccepted target (output j T f b q truth answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight j T f b q truth answers sign) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ sign : Bool, phase j T f b q truth answers sign • output j T f b q truth answers sign
    acceptedL1 (centerAccepted target Y) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let error := 4*(16 : ℝ)^d*nativeFactorizableError J M distance h
  have hError : 0 ≤ error := by
    exact mul_nonneg (by positivity) (nativeFactorizableError_nonneg J M distance h)
  have hScale : 0 ≤ scale := by unfold scale; positivity
  let total := ∑ j ∈ Finset.range d, scale *
    ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
      ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
        |∏ i : ↥T, sourceDefectCoefficient (f i)| * ∑ sign : Bool, weight j T f b q truth answers sign
  have hTerm (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j)
      (f : ↥T → SourceDefectFamily) (b : Bool)
      (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) (sign : Bool) :
      acceptedL1 (centerAccepted target (phase j T f b q truth answers sign • output j T f b q truth answers sign)) ≤
        error * weight j T f b q truth answers sign := by
    rw [cvqcPrivate16_centered_smul]
    refine (mul_le_mul_of_nonneg_right (hPhase j hj T hT f b q truth answers sign) ?_).trans ?_
    · unfold acceptedL1
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · simpa only [one_mul] using hOutput j hj T hT f b q truth answers sign
  have hCombined : acceptedL1 (centerAccepted target Y) ≤ total * error := by
    simp only [total, Finset.sum_mul, mul_assoc, Finset.sum_mul]
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [cvqcPrivate16_centered_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hScale]
    apply mul_le_mul_of_nonneg_left _ hScale
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun truth _ => ?_)
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun answers _ => ?_)
    refine (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [cvqcPrivate16_centered_smul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (cvqcPrivate16_centered_sum_le target _ _).trans (Finset.sum_le_sum fun sign _ =>
      (hTerm j (Finset.mem_range.mp hj) T (Finset.mem_powersetCard.mp hT).2 f b q truth answers sign).trans_eq (mul_comm _ _))
  have hTotal : total ≤ (2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j) :=
    sourcePhysicalCanonicalFamilyCoefficientBudget K d t weight hWeight
  refine hCombined.trans ((mul_le_mul_of_nonneg_right hTotal hError).trans_eq ?_)
  unfold error
  ring

/-- The real signed output retains all pairs of Fourier arms on each
common raw record. Each arm is bounded using its own reference mass
for each equatorial choice and fixed marked reply word. -/
theorem nativePhysicalCanonicalFourierCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℝ)
    {R : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → Type*}
    [∀ j T f b q truth answers s, Fintype (R j T f b q truth answers s)]
    (phase : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℂ)
    (output : (j : ℕ) → (T : Finset (Fin K)) → (f : ↥T → SourceDefectFamily) → (b : Bool) →
      (q : Fin t → Fin 4) → (truth : Fin j → Bool) → (answers : Fin j → Qubits 9) → (sign : Bool) →
        SourcePhysicalFourierIndex j → SourcePhysicalFourierIndex j → R j T f b q truth answers sign → O → ℂ)
    (left right : (j : ℕ) → (T : Finset (Fin K)) → (f : ↥T → SourceDefectFamily) → (b : Bool) →
      (q : Fin t → Fin 4) → (truth : Fin j → Bool) → (answers : Fin j → Qubits 9) → (sign : Bool) →
        SourcePhysicalFourierIndex j → R j T f b q truth answers sign → ℝ)
    (hPhase : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign, ‖phase j T f b q truth answers sign‖ ≤ 1)
    (hLeft : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign i r, 0 ≤ left j T f b q truth answers sign i r)
    (hRight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign i r, 0 ≤ right j T f b q truth answers sign i r)
    (hLeftMass : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, ∑ r, left j T f b q truth answers s ⟨a,v,χ⟩ r) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, ∑ r, right j T f b q truth answers s ⟨a,v,χ⟩ r) ≤ (2 : ℝ)^j)
    (hOutput : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j → ∀ f b q truth answers s i k r,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output j T f b q truth answers s i k r)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*
          Real.sqrt (left j T f b q truth answers s i r * right j T f b q truth answers s k r)) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ s : Bool, phase j T f b q truth answers s • ∑ i, ∑ k, ∑ r, output j T f b q truth answers s i k r
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let weight j T f b q truth answers s :=
    (∑ i, Real.sqrt (∑ r, left j T f b q truth answers s i r)) *
    (∑ k, Real.sqrt (∑ r, right j T f b q truth answers s k r))
  refine (acceptedL1_centerAccepted_ofReal_re_le target Y).trans ?_
  apply nativePhysicalCanonicalCentered_le K d t J M distance h (fun o => (target o : ℂ))
    (fun j T f b q truth answers s => ∑ i, ∑ k, ∑ r, output j T f b q truth answers s i k r) phase weight hPhase
  · intro j hj T hT f b q truth answers
    exact nativePhysicalFourierCrossSignBudget_fixedReplies j
      (fun s i => ∑ r, left j T f b q truth answers s i r)
      (fun s i => ∑ r, right j T f b q truth answers s i r)
      (fun s i => Finset.sum_nonneg fun r _ => hLeft j hj T hT f b q truth answers s i r)
      (fun s i => Finset.sum_nonneg fun r _ => hRight j hj T hT f b q truth answers s i r)
      (hLeftMass j hj T hT f b q truth answers) (hRightMass j hj T hT f b q truth answers)
  · intro j hj T hT f b q truth answers s
    have hError : 0 ≤ 4*(16 : ℝ)^d*nativeFactorizableError J M distance h :=
      mul_nonneg (by positivity) (nativeFactorizableError_nonneg J M distance h)
    simpa only [weight,mul_assoc] using nativePhysicalCenteredCrossSum_le (fun o => (target o : ℂ))
      (output j T f b q truth answers s) (left j T f b q truth answers s) (right j T f b q truth answers s)
      (hLeft j hj T hT f b q truth answers s) (hRight j hj T hT f b q truth answers s) _ hError
      (hOutput j hj T hT f b q truth answers s)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePhysicalCanonicalMarkedAnswers


set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace QSampVerif

open QAlgorithms
open scoped Classical

/-- An independent finite average of the original verifier readouts
preserves their individual centered bounds with the same weights. -/
theorem nativePhysicalCentered_average_le {I O : Type*} [Fintype I] [Fintype O]
    (target : O → ℂ) (output : I → O → ℂ) (bound : I → ℝ)
    (hBound : ∀ i, acceptedL1 (centerAccepted target (output i)) ≤ bound i) :
    acceptedL1 (centerAccepted target ((Fintype.card I : ℂ)⁻¹ • ∑ i, output i)) ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, bound i := by
  have hNorm : ‖(Fintype.card I : ℂ)⁻¹‖ = (Fintype.card I : ℝ)⁻¹ := by
    simp only [norm_inv,Complex.norm_natCast]
  have hSum := fun o : O => norm_sum_le (s := (Finset.univ : Finset I))
    (f := fun i => centerAccepted target (output i) o)
  simp only [map_smul,map_sum,acceptedL1,Pi.smul_apply,norm_smul,hNorm,← Finset.mul_sum,Finset.sum_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ o : O, ∑ i : I, ‖centerAccepted target (output i) o‖ := Finset.sum_le_sum fun o _ => hSum o
    _ = ∑ i : I, ∑ o : O, ‖centerAccepted target (output i) o‖ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hBound i

/-- Combine the actual marked families, majority sectors, Pauli tape
and physical marked replies in their original source fold. -/
theorem nativePhysicalCanonicalMarkedAnswersCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℝ)
    (output : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → O → ℂ)
    (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ (T : Finset (Fin K)), T.card < d →
      ∀ f b q answers, (∑ sign : Bool, weight T f b q answers sign) ≤ (100 : ℝ)^T.card)
    (hOutput : ∀ (T : Finset (Fin K)), T.card < d → ∀ f b q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output T f b q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f b q answers sign) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) • ∑ b : Bool, ∑ q : Fin t → Fin 4,
          ∑ answers : ↥T → Qubits 9, ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • output T f b q answers sign
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let label (j : ℕ) (T : Finset (Fin K)) (answer : Fin j → Qubits 9) : ↥T → Qubits 9 :=
    if h : T.card = j then answer ∘ (T.orderIsoOfFin h).symm else fun _ _ => false
  let active (j : ℕ) : Fin j → Bool := fun _ => false
  let phase (j : ℕ) (_T : Finset (Fin K)) (_b : Bool) (_q : Fin t → Fin 4)
      (_truth : Fin j → Bool) (_answers : Fin j → Qubits 9) (sign : Bool) : ℂ := if sign then -1 else 1
  let W j T f b q truth answers sign :=
    if truth = active j then weight T f b q (label j T answers) sign else 0
  let out j T f b q truth answers sign :=
    if truth = active j then output T f b q (label j T answers) sign else 0
  have hW (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j) (f : ↥T → SourceDefectFamily)
      (b : Bool) (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) :
      (∑ sign : Bool, W j T f b q truth answers sign) ≤ (100 : ℝ)^j := by
    by_cases ht : truth = active j
    · simp only [W,if_pos ht]
      exact hT ▸ hWeight T (hT.symm ▸ hj) f b q (label j T answers)
    · simp only [W,if_neg ht,Finset.sum_const_zero]
      positivity
  have hOut (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j) (f : ↥T → SourceDefectFamily)
      (b : Bool) (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) (sign : Bool) :
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out j T f b q truth answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*W j T f b q truth answers sign := by
    by_cases ht : truth = active j
    · exact (by simpa only [out,W,if_pos ht] using hOutput T (hT.symm ▸ hj) f b q (label j T answers) sign)
    · simp only [out,W,if_neg ht,map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,mul_zero,le_refl]
  have hBound := nativePhysicalCanonicalCentered_le K d t J M distance h (fun o => (target o : ℂ)) out
    (fun j T _ => phase j T) W (by intro j _ T _ f b q truth answers sign; cases sign <;> simp [phase]) hW hOut
  dsimp only at hBound
  let term (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (b : Bool) (q : Fin t → Fin 4)
      (answers : ↥T → Qubits 9) :=
    ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
      ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • output T f b q answers sign
  have hTerm (j : ℕ) (T : Finset (Fin K)) (hT : T.card = j) (b : Bool) (q : Fin t → Fin 4) :
      (∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
        ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
          ∑ sign : Bool, phase j T b q truth answers sign • out j T f b q truth answers sign) =
      ∑ answers : ↥T → Qubits 9, ∑ f : ↥T → SourceDefectFamily, term T f b q answers := by
    rw [Finset.sum_eq_single (active j)]
    · let eq := Equiv.arrowCongr (T.orderIsoOfFin hT).toEquiv (Equiv.refl (Qubits 9))
      have hLabels (answers : Fin j → Qubits 9) : label j T answers = eq answers := by
        simp only [label,dif_pos hT]; rfl
      simpa only [phase,out,if_pos rfl,hLabels,Function.comp_def,term] using eq.sum_comp (fun answers => ∑ f, term T f b q answers)
    · intro truth _ ht
      simp only [out,if_neg ht,smul_zero,Finset.sum_const_zero]
    · simp
  have hFold : (∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ sign : Bool, phase j T b q truth answers sign • out j T f b q truth answers sign) = Y := by
    unfold Y
    refine Finset.sum_congr rfl fun j _ => congrArg ((scale : ℂ) • ·) (Finset.sum_congr rfl fun T hT => ?_)
    have hCard := (Finset.mem_powersetCard.mp hT).2
    let pay (b : Bool) (q : Fin t → Fin 4) (answer : ↥T → Qubits 9) (f : ↥T → SourceDefectFamily) :=
      term T f b q answer
    calc
      _ = ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ answer : ↥T → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          pay b q answer f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun q _ => hTerm j T hCard b q))
      _ = ∑ f : ↥T → SourceDefectFamily, ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ answer : ↥T → Qubits 9,
          pay b q answer f := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (↥T → Qubits 9)))
          (t := (Finset.univ : Finset (↥T → SourceDefectFamily))),
          Finset.sum_comm (s := (Finset.univ : Finset (Fin t → Fin 4)))
            (t := (Finset.univ : Finset (↥T → SourceDefectFamily)))]
        exact Finset.sum_comm
      _ = _ := by simp only [pay,term,Finset.smul_sum]
  rw [show (2 : ℝ)^t / (4 : ℝ)^t = scale from rfl,hFold] at hBound
  exact (acceptedL1_centerAccepted_ofReal_re_le target Y).trans hBound

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePhysicalMarkedFrameBudget


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms
open scoped Classical

noncomputable section

private abbrev cvqcPrivate18_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate18_Profile (j : ℕ) := Fin j → Bool

/-- Count the marked equatorial inputs that enter the original graph. -/
def nativePhysicalProfileEquatorialCount {j : ℕ} (active : Finset (Fin j)) (p : cvqcPrivate18_Profile j) :=
  (active.filter fun a => p a = true).card

/-- Count the marked computational inputs that enter the original graph. -/
def nativePhysicalProfileComputationalCount {j : ℕ} (active : Finset (Fin j)) (p : cvqcPrivate18_Profile j) :=
  (active.filter fun a => p a = false).card

/-- The complete marked mode profile sum only charges the inputs
that actually enter the graph. A mode choice at an unused coordinate
has weight one, for either possible mode. -/
theorem nativePhysicalMarkedModeProfile_sum {j : ℕ} (active : Finset (Fin j)) (x y : ℝ) :
    (∑ p : cvqcPrivate18_Profile j, x^(nativePhysicalProfileEquatorialCount active p) * y^(nativePhysicalProfileComputationalCount active p)) =
      (x+y)^active.card * (2 : ℝ)^(j-active.card) := by
  let f (a : Fin j) (b : Bool) : ℝ := if a ∈ active then if b then x else y else 1
  have hOuter : (Finset.univ : Finset (Fin j)).filter (fun a => a ∈ active) = active := by
    ext a
    simp
  have hOutside : ((Finset.univ : Finset (Fin j)).filter fun a => a ∉ active).card = j-active.card := by
    rw [show (Finset.univ.filter fun a : Fin j => a ∉ active) = Finset.univ \ active by ext a; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  calc
    _ = ∑ p : cvqcPrivate18_Profile j, ∏ a, f a (p a) := by
      apply Finset.sum_congr rfl
      intro p _
      have hBool : (active.filter fun a => ¬ p a = true) = active.filter fun a => p a = false := by
        ext a
        simp only [Finset.mem_filter,Bool.not_eq_true]
      symm
      simp only [f,Finset.prod_ite,hOuter,Finset.prod_const,one_pow,mul_one,hBool,nativePhysicalProfileEquatorialCount,nativePhysicalProfileComputationalCount]
    _ = ∏ a : Fin j, ∑ b : Bool, f a b := (Fintype.prod_sum f).symm
    _ = _ := by
      have hAt (a : Fin j) : (∑ b : Bool, f a b) = if a ∈ active then x+y else 2 := by
        by_cases ha : a ∈ active <;> simp [f,ha]
      simp only [hAt,Finset.prod_ite,Finset.prod_const,hOuter,hOutside]

private theorem cvqcPrivate18_markedFrame_count_sqrt {F R : Type*} [Fintype F] [Fintype R]
    {e z eMax zMax j : ℕ} (he : e ≤ eMax) (hz : z ≤ zMax) (hFrame : Fintype.card F ≤ 2^e)
    (mass : Bool → F × cvqcPrivate18_Labels e z → R → ℝ) (hMass : ∀ s u r, 0 ≤ mass s u r)
    (hPerFrame : ∀ b : F, (∑ ν, ∑ s : Bool, ∑ r : R, mass s (b,ν) r) ≤ (2 : ℝ)^j) :
    (∑ u : F × cvqcPrivate18_Labels e z, Real.sqrt (∑ s : Bool, ∑ r : R, mass s u r)) ≤
      Real.sqrt ((2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax)) := by
  let N := (Fintype.card (F × cvqcPrivate18_Labels e z) : ℝ)
  let I := (16 : ℝ)^eMax * (2 : ℝ)^zMax
  let B := (2 : ℝ)^eMax * (2 : ℝ)^j
  let ref (u : F × cvqcPrivate18_Labels e z) := ∑ s : Bool, ∑ r : R, mass s u r
  have hNonneg (u : F × cvqcPrivate18_Labels e z) : 0 ≤ ref u :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => hMass s u r
  have hCardF : (Fintype.card F : ℝ) ≤ (2 : ℝ)^eMax := by
    exact_mod_cast hFrame.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he)
  have hCardL : (Fintype.card (cvqcPrivate18_Labels e z) : ℝ) ≤ (8 : ℝ)^eMax * (2 : ℝ)^zMax := by
    rw [sourcePhaseCharacter_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) he) (pow_le_pow_right₀ (by norm_num) hz)
      (by positivity) (by positivity)
  have hCard : N ≤ I := by
    unfold N I
    rw [Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul hCardF hCardL (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_assoc,← mul_pow]
    norm_num
  have hTotal : (∑ u, ref u) ≤ B := by
    unfold B ref
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : F, (2 : ℝ)^j := Finset.sum_le_sum fun b _ => hPerFrame b
      _ = (Fintype.card F : ℝ) * (2 : ℝ)^j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardF (by positivity)
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : F × cvqcPrivate18_Labels e z => zero_le_one) hNonneg
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hCS
  refine hCS.trans ?_
  rw [← Real.sqrt_mul (show 0 ≤ (Fintype.card (F × cvqcPrivate18_Labels e z) : ℝ) by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul hCard hTotal (Finset.sum_nonneg fun u _ => hNonneg u) (by unfold I; positivity)).trans_eq ?_
  unfold I B
  rw [show (16 : ℝ)^eMax * 2^zMax * (2^eMax * 2^j) = 2^j * ((16^eMax * 2^eMax) * 2^zMax) by ring,
    ← mul_pow]
  norm_num

private theorem cvqcPrivate18_profile_pair_weight {F G R : Type*} [Fintype F] [Fintype G] [Fintype R]
    {e z e' z' eMax zMax j : ℕ}
    (he : e ≤ eMax) (hz : z ≤ zMax) (he' : e' ≤ eMax) (hz' : z' ≤ zMax)
    (hF : Fintype.card F ≤ 2^e) (hG : Fintype.card G ≤ 2^e')
    (left : Bool → F × cvqcPrivate18_Labels e z → R → ℝ) (right : Bool → G × cvqcPrivate18_Labels e' z' → R → ℝ)
    (hL : ∀ s a r, 0 ≤ left s a r) (hR : ∀ s b r, 0 ≤ right s b r)
    (hLMass : ∀ f : F, (∑ ν, ∑ s : Bool, ∑ r : R, left s (f,ν) r) ≤ (2 : ℝ)^j)
    (hRMass : ∀ g : G, (∑ ω, ∑ s : Bool, ∑ r : R, right s (g,ω) r) ≤ (2 : ℝ)^j) :
    (∑ s : Bool, (∑ a, Real.sqrt (∑ r, left s a r)) * ∑ b, Real.sqrt (∑ r, right s b r)) ≤
      (2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax) := by
  let B := (2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax)
  refine (nativePhysicalCrossSignBudget (fun (s : Bool) a => ∑ r, left s a r)
    (fun s b => ∑ r, right s b r) (fun s a => Finset.sum_nonneg fun r _ => hL s a r)
    (fun s b => Finset.sum_nonneg fun r _ => hR s b r)).trans ?_
  have hLeft := cvqcPrivate18_markedFrame_count_sqrt he hz hF left hL (j := j) hLMass
  have hRight := cvqcPrivate18_markedFrame_count_sqrt he' hz' hG right hR (j := j) hRMass
  calc
    _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul hLeft hRight (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by rw [← sq,Real.sq_sqrt (by unfold B; positivity)]

/-- Sum the normalized original source frame/Fourier arms by their
common marked mode profile. The budget includes the independent
(2^j) reference cost of fixing every marked first reply and every
admitted charged graph frame; unused mode positions have weight one. -/
theorem nativePhysicalCenteredMarkedFrameProfiles {O : Type*} [Fintype O] {j : ℕ}
    (active : Finset (Fin j)) (e z e' z' : cvqcPrivate18_Profile j → ℕ)
    (F G Raw : cvqcPrivate18_Profile j → Type*) [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [∀ i, Fintype (Raw i)]
    (he : ∀ i, e i ≤ nativePhysicalProfileEquatorialCount active i) (hz : ∀ i, z i ≤ nativePhysicalProfileComputationalCount active i)
    (he' : ∀ i, e' i ≤ nativePhysicalProfileEquatorialCount active i) (hz' : ∀ i, z' i ≤ nativePhysicalProfileComputationalCount active i)
    (hFrameLeft : ∀ i, Fintype.card (F i) ≤ 2^(e i)) (hFrameRight : ∀ i, Fintype.card (G i) ≤ 2^(e' i))
    (target : O → ℂ)
    (output : Bool → (i : cvqcPrivate18_Profile j) → F i × cvqcPrivate18_Labels (e i) (z i) → G i × cvqcPrivate18_Labels (e' i) (z' i) → Raw i → O → ℂ)
    (left : Bool → (i : cvqcPrivate18_Profile j) → F i × cvqcPrivate18_Labels (e i) (z i) → Raw i → ℝ)
    (right : Bool → (i : cvqcPrivate18_Profile j) → G i × cvqcPrivate18_Labels (e' i) (z' i) → Raw i → ℝ)
    (hLeft : ∀ s i a r, 0 ≤ left s i a r) (hRight : ∀ s i b r, 0 ≤ right s i b r)
    (hLeftMass : ∀ i (f : F i), (∑ ν, ∑ s : Bool, ∑ r, left s i (f,ν) r) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ i (g : G i), (∑ ω, ∑ s : Bool, ∑ r, right s i (g,ω) r) ≤ (2 : ℝ)^j)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ s i a b r, acceptedL1 (centerAccepted target (output s i a b r)) ≤
      error * Real.sqrt (left s i a r * right s i b r)) :
    let weight (s : Bool) :=
      ∑ i : cvqcPrivate18_Profile j, (∑ a, Real.sqrt (∑ r, left s i a r)) * ∑ b, Real.sqrt (∑ r, right s i b r)
    (∑ s : Bool, weight s) ≤ (68 : ℝ)^j ∧
      ∀ s : Bool, acceptedL1 (centerAccepted target (∑ i : cvqcPrivate18_Profile j, ∑ a, ∑ b, ∑ r, output s i a b r)) ≤
        error * weight s := by
  intro weight
  constructor
  · unfold weight
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : cvqcPrivate18_Profile j, (2 : ℝ)^j * ((32 : ℝ)^(nativePhysicalProfileEquatorialCount active i) * (2 : ℝ)^(nativePhysicalProfileComputationalCount active i)) :=
        Finset.sum_le_sum fun i _ => cvqcPrivate18_profile_pair_weight (he i) (hz i) (he' i) (hz' i)
          (hFrameLeft i) (hFrameRight i) (fun s => left s i) (fun s => right s i)
          (fun s => hLeft s i) (fun s => hRight s i) (hLeftMass i) (hRightMass i)
      _ = (2 : ℝ)^j * ((34 : ℝ)^active.card * (2 : ℝ)^(j-active.card)) := by
        rw [← Finset.mul_sum,nativePhysicalMarkedModeProfile_sum]
        norm_num
      _ ≤ (2 : ℝ)^j * (34 : ℝ)^j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hPow : (2 : ℝ)^(j-active.card) ≤ (34 : ℝ)^(j-active.card) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        refine (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq ?_
        have hCard : active.card ≤ j := (Finset.card_le_univ _).trans_eq (Fintype.card_fin j)
        rw [← pow_add,Nat.add_sub_of_le hCard]
      _ = _ := by rw [← mul_pow]; norm_num
  · intro s
    let rows (i : cvqcPrivate18_Profile j) : O → ℂ := ∑ a, ∑ b, ∑ r, output s i a b r
    calc
      _ ≤ ∑ i : cvqcPrivate18_Profile j, acceptedL1 (centerAccepted target (rows i)) := by
        change acceptedL1 (centerAccepted target (∑ i : cvqcPrivate18_Profile j, rows i)) ≤ _
        simp only [map_sum,acceptedL1,Finset.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ i : cvqcPrivate18_Profile j, error * (∑ a, Real.sqrt (∑ r, left s i a r)) *
          (∑ b, Real.sqrt (∑ r, right s i b r)) :=
        Finset.sum_le_sum fun i _ => nativePhysicalCenteredCrossSum_le target (output s i)
          (left s i) (right s i) (hLeft s i) (hRight s i) error hError (hCross s i)
      _ = _ := by
        unfold weight
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

end

end QSampVerif

end



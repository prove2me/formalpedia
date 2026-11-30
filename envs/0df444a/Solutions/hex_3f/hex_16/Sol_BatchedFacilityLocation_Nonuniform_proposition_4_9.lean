-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.proposition_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:41.756579+00:00
-- url     : https://prove2.me/submissions/bf301632-4320-45f9-9f23-43d05fefa19c

import Mathlib
import Theorems.hex_b7.hex_2d.Thm_BatchedFacilityLocation_Nonuniform_claim_4_10
import Theorems.hex_78.hex_1a.Thm_BatchedFacilityLocation_Nonuniform_claim_4_11
import Theorems.hex_52.hex_2f.Thm_BatchedFacilityLocation_Nonuniform_claim_4_12
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (t : Lev f) (ht : (t : ℝ) ≤ fhat f c) (ρ : ℝ) (hρ : 1 < ρ) :
    Ex f I (KC tb f I c C t) ≤ ENNReal.ofReal ((harmonic I.B : ℚ) : ℝ) ∧
      Ex f I (LC tb f I c C t) ≤
        ENNReal.ofReal (3 + Real.log I.n / Real.log ρ +
          Real.log (1 + 2 * (ρ - 1) * connC I.loc c C / (t : ℝ))) := by
  refine ⟨claim_4_11 tb f hf I hI c C t ht, ?_⟩
  refine (claim_4_12 tb f hf I hI c C t ht ρ hρ).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have htpos : 0 < (t : ℝ) := by
    obtain ⟨y, hy⟩ := Finset.mem_image.1 t.2
    rw [← hy.2]; unfold fhat; positivity
  have hxi0 : 0 ≤ ∑ i ∈ C, xi f c (I.loc i) t :=
    Finset.sum_nonneg (fun i _ => (claim_4_10 tb f hf c (I.loc i) t ht).1.1)
  have hxi : ∑ i ∈ C, xi f c (I.loc i) t ≤ 2 * connC I.loc c C := by
    unfold connC
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (claim_4_10 tb f hf c (I.loc i) t ht).1.2)
  have hρ1 : 0 ≤ ρ - 1 := by linarith
  have hpos : 0 < 1 + (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ) := by
    have : 0 ≤ (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ) := by positivity
    linarith
  have hle : 1 + (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ) ≤
      1 + 2 * (ρ - 1) * connC I.loc c C / (t : ℝ) := by
    have : (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) ≤ 2 * (ρ - 1) * connC I.loc c C := by
      have := mul_le_mul_of_nonneg_left hxi hρ1
      linarith
    have := div_le_div_of_nonneg_right this htpos.le
    linarith
  have := Real.log_le_log hpos hle
  linarith

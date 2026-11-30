-- Prove2me | solution 1 for Auto.aux_mainTwisted_weighted_tsum_sq_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:06:47.360277+00:00
-- url     : https://prove2.me/submissions/b54be80f-c57e-4115-88c9-cfe43f84f5d7

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

lemma cs_tsum_aux (a u e : ℕ → ℝ≥0∞) (h : ∀ q, a q ^ 2 ≤ u q * e q) :
    (∑' q, a q) ^ 2 ≤ (∑' q, u q) * ∑' q, e q := by
  have hpt : ∀ q, a q ≤ u q ^ ((2 : ℝ)⁻¹) * e q ^ ((2 : ℝ)⁻¹) := by
    intro q
    have h1 : a q = (a q ^ 2) ^ ((2 : ℝ)⁻¹) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (h q) (by norm_num)
  have hfin : ∀ s : Finset ℕ, ∑ q ∈ s, a q ≤ (∑' q, u q) ^ ((2 : ℝ)⁻¹) * (∑' q, e q) ^ ((2 : ℝ)⁻¹) := by
    intro s
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have hh := ENNReal.inner_le_Lp_mul_Lq s (fun i => u i ^ ((2 : ℝ)⁻¹)) (fun i => e i ^ ((2 : ℝ)⁻¹)) hpq
    have ee : ∀ x : ℝ≥0∞, (x ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp only [ee, one_div] at hh
    calc ∑ q ∈ s, a q ≤ ∑ q ∈ s, u q ^ ((2 : ℝ)⁻¹) * e q ^ ((2 : ℝ)⁻¹) := Finset.sum_le_sum (fun q _ => hpt q)
      _ ≤ (∑ q ∈ s, u q) ^ ((2 : ℝ)⁻¹) * (∑ q ∈ s, e q) ^ ((2 : ℝ)⁻¹) := hh
      _ ≤ (∑' q, u q) ^ ((2 : ℝ)⁻¹) * (∑' q, e q) ^ ((2 : ℝ)⁻¹) := by
          gcongr
          · exact ENNReal.sum_le_tsum s
          · exact ENNReal.sum_le_tsum s
  have htsum : ∑' q, a q ≤ (∑' q, u q) ^ ((2 : ℝ)⁻¹) * (∑' q, e q) ^ ((2 : ℝ)⁻¹) :=
    ENNReal.summable.tsum_le_of_sum_le hfin
  calc (∑' q, a q) ^ 2 ≤ ((∑' q, u q) ^ ((2 : ℝ)⁻¹) * (∑' q, e q) ^ ((2 : ℝ)⁻¹)) ^ 2 := by gcongr
    _ = (∑' q, u q) * ∑' q, e q := by
        rw [mul_pow, ← ENNReal.rpow_natCast ((∑' q, u q) ^ ((2 : ℝ)⁻¹)),
          ← ENNReal.rpow_natCast ((∑' q, e q) ^ ((2 : ℝ)⁻¹)), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

theorem solution{J : ℕ}
    (a : ℕ → Fin J → ℝ≥0∞) (u : ℕ → ℝ≥0∞) (e : ℕ → Fin J → ℝ≥0∞)
    (h : ∀ q j, (a q j) ^ 2 ≤ u q * e q j) :
    ∑ j, (∑' q, a q j) ^ 2 ≤
      (∑' q, u q) * ∑' q, ∑ j, e q j := by
  calc ∑ j, (∑' q, a q j) ^ 2 ≤ ∑ j, (∑' q, u q) * ∑' q, e q j :=
        Finset.sum_le_sum (fun j _ => cs_tsum_aux (fun q => a q j) u (fun q => e q j) (fun q => h q j))
    _ = (∑' q, u q) * ∑' q, ∑ j, e q j := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Summable.tsum_finsetSum (fun j _ => ENNReal.summable)).symm

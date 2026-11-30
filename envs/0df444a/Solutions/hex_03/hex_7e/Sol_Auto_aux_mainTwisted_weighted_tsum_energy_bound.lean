-- Prove2me | solution 1 for Auto.aux_mainTwisted_weighted_tsum_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:06:53.679579+00:00
-- url     : https://prove2.me/submissions/178fdb97-0b72-43bf-a62e-fa9fec69dd1e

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
    (a : ℕ → Fin J → ℝ≥0∞) (v B : ℕ → ℝ≥0∞) (P U V : ℝ≥0∞)
    (hv0 : ∀ q, v q ≠ 0) (hvt : ∀ q, v q ≠ ∞)
    (henergy : ∀ q, ∑ j, (a q j) ^ 2 ≤ B q * P)
    (hU : (∑' q, (v q)⁻¹) ≤ U)
    (hV : (∑' q, v q * B q) ≤ V) :
    ∑ j, (∑' q, a q j) ^ 2 ≤ U * (V * P) := by
  have hpt : ∀ q j, (a q j) ^ 2 ≤ (v q)⁻¹ * (v q * (a q j) ^ 2) := by
    intro q j
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hv0 q) (hvt q), one_mul]
  calc ∑ j, (∑' q, a q j) ^ 2 ≤ ∑ j, (∑' q, (v q)⁻¹) * ∑' q, v q * (a q j) ^ 2 :=
        Finset.sum_le_sum (fun j _ => cs_tsum_aux (fun q => a q j) (fun q => (v q)⁻¹)
          (fun q => v q * (a q j) ^ 2) (fun q => hpt q j))
    _ = (∑' q, (v q)⁻¹) * ∑' q, v q * ∑ j, (a q j) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Summable.tsum_finsetSum (fun j _ => ENNReal.summable)]
        congr 1; funext q; rw [Finset.mul_sum]
    _ ≤ U * ∑' q, v q * (B q * P) := by
        gcongr with q
        exact henergy q
    _ = U * ((∑' q, v q * B q) * P) := by
        congr 1
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext q; ring
    _ ≤ U * (V * P) := by gcongr

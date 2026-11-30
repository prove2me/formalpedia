-- Prove2me | solution 1 for Auto.aux_mainTwisted_weighted_finset_energy
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:50:03.174679+00:00
-- url     : https://prove2.me/submissions/19d33619-dcf3-4e78-94d6-a202bc766f0b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{ι : Type*} [Fintype ι] {J : ℕ}
    (a : ι → Fin J → ℝ≥0∞) (v B : ι → ℝ≥0∞) (P : ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvt : ∀ i, v i ≠ ∞)
    (henergy : ∀ i, ∑ j, (a i j) ^ 2 ≤ B i * P) :
    ∑ j, (∑ i, a i j) ^ 2 ≤
      (∑ i, (v i)⁻¹) * ((∑ i, v i * B i) * P) := by
  have key : ∀ j, (∑ i, a i j) ^ 2 ≤ (∑ i, (v i)⁻¹) * ∑ i, v i * (a i j) ^ 2 := by
    intro j
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have h := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun i => (v i)⁻¹ ^ ((2 : ℝ)⁻¹))
      (fun i => v i ^ ((2 : ℝ)⁻¹) * a i j) hpq
    have e1 : ∀ i, (v i)⁻¹ ^ ((2 : ℝ)⁻¹) * (v i ^ ((2 : ℝ)⁻¹) * a i j) = a i j := by
      intro i
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.inv_mul_cancel (hv0 i) (hvt i), ENNReal.one_rpow, one_mul]
    have e2 : ∀ i, ((v i)⁻¹ ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = (v i)⁻¹ := by
      intro i; rw [← ENNReal.rpow_mul]; norm_num
    have e3 : ∀ i, (v i ^ ((2 : ℝ)⁻¹) * a i j) ^ (2 : ℝ) = v i * (a i j) ^ 2 := by
      intro i
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]; norm_num
    simp only [e1, e2, e3] at h
    calc (∑ i, a i j) ^ 2 ≤ ((∑ i, (v i)⁻¹) ^ (1 / (2 : ℝ)) * (∑ i, v i * a i j ^ 2) ^ (1 / (2 : ℝ))) ^ 2 := by
          gcongr
      _ = (∑ i, (v i)⁻¹) * ∑ i, v i * (a i j) ^ 2 := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∑ i, v i * a i j ^ 2) ^ (1 / (2 : ℝ))),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  calc ∑ j, (∑ i, a i j) ^ 2 ≤ ∑ j, (∑ i, (v i)⁻¹) * ∑ i, v i * (a i j) ^ 2 :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = (∑ i, (v i)⁻¹) * ∑ i, v i * ∑ j, (a i j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    _ ≤ (∑ i, (v i)⁻¹) * ((∑ i, v i * B i) * P) := by
        gcongr
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => by rw [mul_assoc]; gcongr; exact henergy i)

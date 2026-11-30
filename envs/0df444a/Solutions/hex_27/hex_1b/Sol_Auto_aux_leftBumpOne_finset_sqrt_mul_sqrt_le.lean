-- Prove2me | solution 1 for Auto.aux_leftBumpOne_finset_sqrt_mul_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:45:58.321033+00:00
-- url     : https://prove2.me/submissions/dced0653-d754-4ee0-855e-4727556787b9

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{ι : Type*} (κ : Finset ι)
    (p q : ι → ℝ≥0∞) :
    (∑ i ∈ κ, p i ^ ((2 : ℝ)⁻¹) * q i ^ ((2 : ℝ)⁻¹)) ≤
      (∑ i ∈ κ, p i) ^ ((2 : ℝ)⁻¹) *
        (∑ i ∈ κ, q i) ^ ((2 : ℝ)⁻¹) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.inner_le_Lp_mul_Lq κ (fun i => p i ^ ((2 : ℝ)⁻¹)) (fun i => q i ^ ((2 : ℝ)⁻¹)) hpq
  have e : ∀ x : ℝ≥0∞, (x ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e] at h
  simpa [one_div] using h

-- Prove2me | solution 1 for LeastSquares.empiricalProcess_increment_mgf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:42.140412+00:00
-- url     : https://prove2.me/submissions/14c2a9b3-b0b1-4d8a-bd40-2599feb349c1

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_6f.hex_74.Thm_LeastSquares_empiricalProcess_increment_eq_weighted_sum
import Theorems.hex_9a.hex_0a.Thm_LeastSquares_empiricalProcess_increment_variance
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) [NeZero n] (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) =
    Real.exp (t^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / (2 * n)) := by
  -- Expand the increment as weighted sum
  conv_lhs =>
    arg 2
    ext w
    rw [empiricalProcess_increment_eq_weighted_sum]
  -- Set up coefficients a_i = d_i / n
  set a : Fin n → ℝ := fun i => (n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i)
  -- Step 1: Convert exponent to form t * ∑ᵢ aᵢ * wᵢ
  have h_exp_form : ∀ w : Fin n → ℝ, t * ∑ i, a i * w i = ∑ i, t * a i * w i := fun w => by
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring
  -- Step 2: Use exp_sum to convert exp(∑) to ∏ exp
  have h_exp_prod : ∀ w : Fin n → ℝ,
      Real.exp (∑ i, t * a i * w i) = ∏ i : Fin n, Real.exp (t * a i * w i) := fun w => by
    exact Real.exp_sum (Finset.univ) (fun i => t * a i * w i)
  -- Step 3: Rewrite the integral
  conv_lhs =>
    arg 2
    ext w
    rw [h_exp_form, h_exp_prod]
  -- Step 4: Expand stdGaussianPi and use Fubini
  unfold stdGaussianPi
  -- Use integral_fin_nat_prod_eq_prod to factor the integral
  have h_fubini : (∫ w : (i : Fin n) → ℝ, ∏ i, Real.exp (t * a i * w i) ∂(Measure.pi fun _ => gaussianReal 0 1)) =
      ∏ i : Fin n, ∫ x : ℝ, Real.exp (t * a i * x) ∂(gaussianReal 0 1) := by
    exact integral_fin_nat_prod_eq_prod (fun i x => Real.exp (t * a i * x))
  rw [h_fubini]
  -- Step 5: Compute each factor using mgf_gaussianReal
  -- Each integral ∫ exp(t * aᵢ * x) d(gaussianReal 0 1) = exp((t * aᵢ)² / 2)
  have h_mgf : ∀ i : Fin n, ∫ x : ℝ, Real.exp (t * a i * x) ∂(gaussianReal 0 1) =
      Real.exp ((t * a i)^2 / 2) := fun i => by
    have h_map : Measure.map id (gaussianReal 0 1) = gaussianReal 0 1 := Measure.map_id
    have hmgf := mgf_gaussianReal h_map (t * a i)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, zero_add, one_mul] at hmgf
    convert hmgf using 2
  simp_rw [h_mgf]
  -- Step 6: Convert ∏ exp back to exp ∑ using exp_sum
  rw [← Real.exp_sum]
  -- Step 7: Simplify the exponent
  congr 1
  -- We need: ∑ i, (t * a i)² / 2 = t² * ‖d‖_n² / (2n)
  have h_sum_sq : ∑ i : Fin n, (t * a i)^2 / 2 = t^2 / 2 * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring
  rw [h_sum_sq]
  -- Use empiricalProcess_increment_variance to finish
  have h_var := empiricalProcess_increment_variance n x g₁ g₂
  -- Convert a i to the explicit form
  have h_a_eq : ∀ i, a i = (n : ℝ)⁻¹ * diffValues n x g₁ g₂ i := fun i => rfl
  simp_rw [h_a_eq] at h_var ⊢
  rw [h_var]
  ring
end LeastSquares

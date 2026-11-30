-- Prove2me | solution 1 for HansonWright.integral_exp_mul_sq_le_one_add_linear_add_tail_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:05:59.80415+00:00
-- url     : https://prove2.me/submissions/563ada75-7319-4e01-8240-a00223db2664

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_cd.hex_14.Thm_HansonWright_integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_74.hex_d8.Thm_HansonWright_summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le
import Theorems.hex_ec.hex_25.Thm_HansonWright_integral_exp_mul_sq_eq_tsum_integrals
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
      1 + θ * ∫ ω, X ω ^ 2 ∂μ +
        exp 1 * (((θ * C0 * exp 1) ^ 2) * (1 - θ * C0 * exp 1)⁻¹) := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  let term : ℕ → ℝ :=
    fun m => ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by simpa [r, hr_def] using hθ_small
  have hsum : Summable term := by
    simpa [term] using
      summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small
  have hterm0 : term 0 = 1 := by
    dsimp [term]
    simp
  have hterm1 : term 1 = θ * ∫ ω, X ω ^ 2 ∂μ := by
    dsimp [term]
    simp
    rw [integral_const_mul]
  have htail_sum : Summable fun n : ℕ => term (n + 2) := by
    exact (summable_nat_add_iff (f := term) 2).mpr hsum
  have hgeom_tail : Summable fun n : ℕ => exp 1 * r ^ (n + 2) := by
    have hgeom_base : Summable fun n : ℕ => r ^ n :=
      summable_geometric_of_lt_one hr_nonneg hr_lt
    have hgeom_shift : Summable fun n : ℕ => r ^ (n + 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => r ^ n) 2).mpr hgeom_base
    exact hgeom_shift.mul_left (exp 1)
  rw [integral_exp_mul_sq_eq_tsum_integrals h hθ (by simpa [term] using hsum)]
  change (∑' m : ℕ, term m) ≤
    1 + θ * ∫ ω, X ω ^ 2 ∂μ + exp 1 * (r ^ 2 * (1 - r)⁻¹)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1] at hsplit
  rw [← hsplit]
  gcongr
  calc
    (∑' n : ℕ, term (n + 2)) ≤ ∑' n : ℕ, exp 1 * r ^ (n + 2) := by
      refine Summable.tsum_le_tsum ?_ htail_sum hgeom_tail
      intro n
      simpa [term, r, hr_def] using
        integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le (n + 2)
    _ = exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
      rw [tsum_mul_left]
      rw [show (∑' n : ℕ, r ^ (n + 2)) = r ^ 2 * (1 - r)⁻¹ by
        have hgeom_base : Summable fun n : ℕ => r ^ n :=
          summable_geometric_of_lt_one hr_nonneg hr_lt
        have hsplit2 := hgeom_base.sum_add_tsum_nat_add 2
        rw [Finset.sum_range_succ, Finset.sum_range_one,
          tsum_geometric_of_lt_one hr_nonneg hr_lt] at hsplit2
        have hshift : (∑' n : ℕ, r ^ (n + 2)) = (1 - r)⁻¹ - (1 + r) := by
          linarith
        rw [hshift]
        have hden : 1 - r ≠ 0 := by linarith
        field_simp [hden]
        ring]
end HansonWright

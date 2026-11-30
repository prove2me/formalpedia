-- Prove2me | solution 1 for GaussianPoincare.tendsto_n_times_sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:20.366477+00:00
-- url     : https://prove2.me/submissions/acdbaab3-f5f5-4955-97b9-b01c68d169e4

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_a2.hex_59.Thm_GaussianPoincare_tendsto_integral_deriv_sq
import Theorems.hex_e0.hex_24.Thm_GaussianPoincare_tendsto_n_sq_diff_sub_four_deriv_sq
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by
  -- We show this by writing aₙ = (aₙ - bₙ) + bₙ where
  -- aₙ = n * E[(f(a⁺) - f(a⁻))²]
  -- bₙ = 4 * E[(f'(Sₙ))²]
  -- We've shown aₙ - bₙ → 0 and bₙ → 4 * E[(f'(X))²]
  have h1 : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1) -
      4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 0) := tendsto_n_sq_diff_sub_four_deriv_sq hf
  have h2 : Tendsto (fun n => 4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2
        ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by
    apply Tendsto.const_mul
    -- Use change of variables: ∫ g(Sₙ) dμ = ∫ g d(law of Sₙ)
    have hcov : ∀ n, ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2
        ∂rademacherProductMeasure (n + 1) =
        ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure := by
      intro n
      have hrademacherLaw : (rademacherLaw (n + 1)).toMeasure =
          (rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) := rfl
      rw [hrademacherLaw]
      exact (integral_map (measurable_rademacherSumProd (n + 1)).aemeasurable
        ((deriv_continuous_of_compactlySupported hf).pow 2).aestronglyMeasurable).symm
    simp_rw [hcov]
    exact tendsto_integral_deriv_sq hf
  -- Combine: aₙ = (aₙ - bₙ) + bₙ
  have heq : (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1)) =
      (fun n : ℕ => ((↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1) -
      4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1)) +
      4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1)) := by
    ext n; ring
  rw [heq]
  simpa using h1.add h2
end GaussianPoincare

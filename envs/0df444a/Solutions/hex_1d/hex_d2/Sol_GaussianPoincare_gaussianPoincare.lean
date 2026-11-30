-- Prove2me | solution 1 for GaussianPoincare.gaussianPoincare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:24.92688+00:00
-- url     : https://prove2.me/submissions/a53be7e1-20d7-4b06-a827-a69cb02a9662

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f0.hex_2d.Thm_GaussianPoincare_tendsto_sqrt_atTop
import Theorems.hex_a2.hex_59.Thm_GaussianPoincare_tendsto_integral_deriv_sq
import Theorems.hex_05.hex_c5.Thm_GaussianPoincare_tendsto_variance_f
import Theorems.hex_db.hex_52.Thm_GaussianPoincare_tendsto_error_term_1
import Theorems.hex_16.hex_f1.Thm_GaussianPoincare_taylor_bound_on_law
import Theorems.hex_f8.hex_13.Thm_GaussianPoincare_memLp_of_compactlySupported

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x => f x) stdGaussianMeasure ≤
    ∫ x, (deriv f x)^2 ∂stdGaussianMeasure := by
  -- Step 1: Get the bounds for f'
  let K := secondDerivBound f hf
  obtain ⟨C', hC'_nonneg, hC'⟩ := deriv_bounded_of_compactlySupported hf

  -- Step 2: Express variance as E[f²] - (E[f])²
  have hvar_def : variance (fun x => f x) stdGaussianMeasure =
      ∫ x, (f x)^2 ∂stdGaussianMeasure - (∫ x, f x ∂stdGaussianMeasure)^2 := by
    rw [variance_eq_sub]
    · simp only [Pi.pow_apply]
    · exact memLp_of_compactlySupported hf

  rw [hvar_def]

  -- Step 3: Define the sequences for the limit argument
  let a := fun n : ℕ => ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure -
                         (∫ x, f x ∂(rademacherLaw (n + 1)).toMeasure)^2

  let b := fun n : ℕ => ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure +
    4 * K / Real.sqrt (n + 1 : ℝ) * ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure +
    4 * K^2 / (n + 1 : ℝ)

  -- Step 4: Show aₙ → Var(f(X))
  have ha : Tendsto a atTop (𝓝 (∫ x, (f x)^2 ∂stdGaussianMeasure -
                                  (∫ x, f x ∂stdGaussianMeasure)^2)) := by
    exact tendsto_variance_f hf

  -- Step 5: Show bₙ → E[(f')²(X)]
  have hb : Tendsto b atTop (𝓝 (∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by
    -- The main term converges
    have h1 : Tendsto (fun n => ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure) atTop
        (𝓝 (∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := tendsto_integral_deriv_sq hf
    -- Error term 1: 4K²/n → 0
    have h2 : Tendsto (fun n : ℕ => 4 * K^2 / (n + 1 : ℝ)) atTop (𝓝 0) := tendsto_error_term_1 K
    -- Error term 2: (4K/√n) * ∫|f'| → 0
    -- First, ∫|f'| is bounded by C' for any probability measure
    have h3 : Tendsto (fun n : ℕ => 4 * K / Real.sqrt (n + 1 : ℝ) *
        ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure) atTop (𝓝 0) := by
      -- The integral is bounded by C'
      have hbd : ∀ n, |∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure| ≤ C' := by
        intro n
        rw [abs_of_nonneg]
        · calc ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure
              ≤ ∫ _, C' ∂(rademacherLaw (n + 1)).toMeasure := by
                  apply integral_mono_of_nonneg
                  · exact ae_of_all _ (fun _ => abs_nonneg _)
                  · exact integrable_const C'
                  · exact ae_of_all _ (fun x => hC' x)
            _ = C' := by simp
        · exact integral_nonneg (fun _ => abs_nonneg _)
      -- (4K/√n) * (bounded term) → 0
      have hsqrt_tendsto : Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
        have h' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp h')
      have h4K : Tendsto (fun n : ℕ => 4 * K * (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using hsqrt_tendsto.const_mul (4 * K)
      have h4KC' : Tendsto (fun n : ℕ => |4 * K * (Real.sqrt (n + 1 : ℝ))⁻¹| * C') atTop (𝓝 0) := by
        have := h4K.abs.mul_const C'
        simp only [abs_zero, zero_mul] at this
        exact this
      apply squeeze_zero_norm _ h4KC'
      intro n
      rw [Real.norm_eq_abs]
      calc |4 * K / Real.sqrt (n + 1 : ℝ) *
            ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure|
          = |4 * K / Real.sqrt (n + 1 : ℝ)| *
            |∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure| := abs_mul _ _
        _ ≤ |4 * K / Real.sqrt (n + 1 : ℝ)| * C' := by
            apply mul_le_mul_of_nonneg_left (hbd n) (abs_nonneg _)
        _ = |4 * K * (Real.sqrt (n + 1 : ℝ))⁻¹| * C' := by
            simp only [div_eq_mul_inv]
    -- Combine: main + error1 + error2 → main + 0 + 0 = main
    have hsum : Tendsto (fun n => ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure +
        4 * K / Real.sqrt (n + 1 : ℝ) * ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure +
        4 * K^2 / (n + 1 : ℝ)) atTop
        (𝓝 (∫ x, (deriv f x)^2 ∂stdGaussianMeasure + 0 + 0)) := by
      apply Tendsto.add
      apply Tendsto.add h1 h3
      exact h2
    simp only [add_zero] at hsum
    exact hsum

  -- Step 6: Show aₙ ≤ bₙ for all n (using Taylor bound)
  have hab : ∀ n : ℕ, a n ≤ b n := by
    intro n
    exact taylor_bound_on_law hf n

  -- Step 7: Apply le_of_tendsto_of_tendsto' to get the limit inequality
  exact le_of_tendsto_of_tendsto' ha hb hab
end GaussianPoincare

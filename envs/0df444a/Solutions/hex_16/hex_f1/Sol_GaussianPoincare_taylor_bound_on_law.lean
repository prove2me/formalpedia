-- Prove2me | solution 1 for GaussianPoincare.taylor_bound_on_law
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:24:10.485408+00:00
-- url     : https://prove2.me/submissions/673140e4-6f90-4764-a290-7ea937b0d3f7

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
import Theorems.hex_8f.hex_08.Thm_TaylorBound_variance_rademacherSum_taylor_bound


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (n : ℕ) :
    ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure -
      (∫ x, f x ∂(rademacherLaw (n + 1)).toMeasure)^2 ≤
    ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure +
    4 * secondDerivBound f hf / Real.sqrt (n + 1 : ℝ) *
      ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure +
    4 * (secondDerivBound f hf)^2 / (n + 1 : ℝ) := by
  -- The Taylor bound is stated on the product space
  have hprod := variance_rademacherSum_taylor_bound (n := n + 1) hf
  -- The law of Sₙ under rademacherProductMeasure is rademacherLaw
  have hrademacherLaw : (rademacherLaw (n + 1)).toMeasure =
      (rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) := rfl
  -- Use change of variables: ∫ g d(μ.map Sₙ) = ∫ g ∘ Sₙ dμ
  simp only [hrademacherLaw]
  have haem : AEMeasurable (rademacherSumProd (n + 1)) (rademacherProductMeasure (n + 1)) :=
    Measurable.aemeasurable (measurable_rademacherSumProd (n + 1))
  -- Rewrite each integral using change of variables
  have eq1 : ∫ x, (f x)^2 ∂(rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) =
      ∫ x, (f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1) := by
    simpa only [Pi.pow_apply] using
      integral_map haem (hf.continuous.pow 2).aestronglyMeasurable
  have eq2 : ∫ x, f x ∂(rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) =
      ∫ x, f (rademacherSumProd (n + 1) x) ∂rademacherProductMeasure (n + 1) := by
    rw [integral_map haem hf.continuous.aestronglyMeasurable]
  have eq3 : ∫ x, (deriv f x)^2 ∂(rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) =
      ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1) := by
    simpa only [Pi.pow_apply] using
      integral_map haem ((deriv_continuous_of_compactlySupported hf).pow 2).aestronglyMeasurable
  have eq4 : ∫ x, |deriv f x| ∂(rademacherProductMeasure (n + 1)).map (rademacherSumProd (n + 1)) =
      ∫ x, |deriv f (rademacherSumProd (n + 1) x)| ∂rademacherProductMeasure (n + 1) := by
    rw [integral_map haem (deriv_continuous_of_compactlySupported hf).abs.aestronglyMeasurable]
  rw [eq1, eq2, eq3, eq4]
  -- Convert variance on product space
  have hvar : variance (fun x => f (rademacherSumProd (n + 1) x)) (rademacherProductMeasure (n + 1)) =
      ∫ x, (f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1) -
      (∫ x, f (rademacherSumProd (n + 1) x) ∂rademacherProductMeasure (n + 1))^2 := by
    rw [variance_eq_sub]
    · simp only [Pi.pow_apply]
    · -- Use that f ∘ rademacherSumProd is MemLp 2
      obtain ⟨C, hC⟩ := hf.bounded
      have hasm : AEStronglyMeasurable (fun x => f (rademacherSumProd (n + 1) x))
          (rademacherProductMeasure (n + 1)) :=
        hf.continuous.aestronglyMeasurable.comp_aemeasurable haem
      refine memLp_of_bounded (a := -C) (b := C) ?_ hasm 2
      refine ae_of_all _ (fun x => ?_)
      simp only [Set.mem_Icc]
      have hbound := hC (rademacherSumProd (n + 1) x)
      rw [Real.norm_eq_abs] at hbound
      have habs := abs_le.mp hbound
      exact ⟨habs.1, habs.2⟩
  rw [← hvar]
  -- Now use the Taylor bound, adjusting for cast differences
  have hcast2 : (n + 1 : ℕ) = ((n : ℝ) + 1) := by simp
  simp only [hcast2] at hprod
  exact hprod
end GaussianPoincare

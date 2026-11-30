-- Prove2me | solution 1 for GaussianPoincare.rescaledDiff_eq_deriv_at_intermediate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:16:26.629129+00:00
-- url     : https://prove2.me/submissions/9b57a9e8-40d1-49dc-9d25-8b44506d883b

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f0.hex_b8.Thm_TaylorBound_aPlusProd_sub_aMinusProd
import Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] (x : RademacherSpace n) :
    ∃ ξ : ℝ, ξ ∈ Set.Ioo (aMinusProd n 0 x) (aPlusProd n 0 x) ∧
      rescaledDiff n f x = deriv f ξ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff := aPlusProd_sub_aMinusProd n x
  have hlt : aMinusProd n 0 x < aPlusProd n 0 x := by
    have hpos : (2 : ℝ) / Real.sqrt n > 0 := div_pos (by norm_num) hsqrt_pos
    linarith [hdiff]
  have hdiff_f := TaylorBound.differentiable_of_contDiff2 hf.1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt
    hdiff_f.continuous.continuousOn (hdiff_f.differentiableOn.mono Set.Ioo_subset_Icc_self)
  use ξ, hξ_mem
  unfold rescaledDiff
  have hne : aPlusProd n 0 x - aMinusProd n 0 x ≠ 0 := by
    rw [hdiff]
    exact ne_of_gt (div_pos (by norm_num) hsqrt_pos)
  calc Real.sqrt n / 2 * (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))
      = Real.sqrt n / 2 * (deriv f ξ * (aPlusProd n 0 x - aMinusProd n 0 x)) := by
          congr 1
          field_simp [hne] at hξ_eq ⊢
          linarith
    _ = Real.sqrt n / 2 * deriv f ξ * (2 / Real.sqrt n) := by rw [hdiff]; ring
    _ = deriv f ξ := by field_simp
end GaussianPoincare

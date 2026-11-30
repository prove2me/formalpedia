-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_integral_comp_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:04:34.440136+00:00
-- url     : https://prove2.me/submissions/7e0dcd3d-579c-4b30-9f18-e59cb043e789

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(H : ℝ → ℂ) (hH : ContDiff ℝ 1 H) (C : ℝ) (hC : 0 ≤ C)
    (hHbound : ∀ y : ℝ, ‖deriv H y‖ ≤ C) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2, H (t * z))
      (∫ t : ℝ in Icc (1 : ℝ) 2, (t : ℝ) • deriv H (t * x)) x := by
  have hH1 : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hdc : Continuous (deriv H) := hH.continuous_deriv (by norm_num)
  have hHc : Continuous H := hH.continuous
  set μ := (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2) with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; exact isFiniteMeasure_restrict.mpr (by simp)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x)
    (F := fun z t => H (t * z)) (F' := fun z t => (t : ℝ) • deriv H (t * z))
    (bound := fun _ => 2 * C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z => (hHc.comp (by fun_prop)).aestronglyMeasurable)
    ((hHc.comp (by fun_prop)).integrableOn_Icc)
    ((continuous_id.smul (hdc.comp (by fun_prop))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])]
      have := hHbound (t * z)
      nlinarith [ht.2, norm_nonneg (deriv H (t * z))])
    (integrable_const _)
    (by
      filter_upwards with t z _
      have h1 := (hH1 (t * z)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => t * z) t z := by simpa using (hasDerivAt_id z).const_mul t
      exact h1.scomp z h2)
  exact key.2

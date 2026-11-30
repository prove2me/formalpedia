-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_integral_comp_inv_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:04:41.441652+00:00
-- url     : https://prove2.me/submissions/04390f9d-317b-4172-b2f2-6a9c9229f86a

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (C : ℝ)
    (hHbound : ∀ y : ℝ, ‖deriv H y‖ ≤ C) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2,
        H (t * z) * ((t⁻¹ : ℝ) : ℂ))
      (∫ t : ℝ in Icc (1 : ℝ) 2, deriv H (t * x)) x := by
  have hH1 : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hdc : Continuous (deriv H) := hH.continuous_deriv (by norm_num)
  have hHc : Continuous H := hH.continuous
  set μ := (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2) with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; exact isFiniteMeasure_restrict.mpr (by simp)
  have hinv : ContinuousOn (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) (Icc (1 : ℝ) 2) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono (fun t ht => by
      show t ≠ 0
      linarith [ht.1]))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x)
    (F := fun z t => H (t * z) * ((t⁻¹ : ℝ) : ℂ))
    (F' := fun z t => ((t : ℝ) • deriv H (t * z)) * ((t⁻¹ : ℝ) : ℂ))
    (bound := fun _ => C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z => ((hHc.comp (by fun_prop)).measurable.mul
      (Complex.measurable_ofReal.comp measurable_inv)).aestronglyMeasurable)
    (((hHc.comp (by fun_prop)).continuousOn.mul hinv).integrableOn_Icc)
    (((continuous_id.smul (hdc.comp (by fun_prop))).measurable.mul
      (Complex.measurable_ofReal.comp measurable_inv)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z _
      have ht0 : 0 < t := by linarith [ht.1]
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht0)]
      rw [show t * ‖deriv H (t * z)‖ * t⁻¹ = ‖deriv H (t * z)‖ by field_simp]
      exact hHbound (t * z))
    (integrable_const _)
    (by
      filter_upwards with t z _
      have h1 := (hH1 (t * z)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => t * z) t z := by simpa using (hasDerivAt_id z).const_mul t
      exact (h1.scomp z h2).mul_const _)
  have hint : (∫ t in Icc (1 : ℝ) 2, ((t : ℝ) • deriv H (t * x)) * ((t⁻¹ : ℝ) : ℂ)) =
      ∫ t in Icc (1 : ℝ) 2, deriv H (t * x) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simp only
    rw [Complex.real_smul, mul_comm, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht0]
    simp
  rw [← hint]
  exact key.2

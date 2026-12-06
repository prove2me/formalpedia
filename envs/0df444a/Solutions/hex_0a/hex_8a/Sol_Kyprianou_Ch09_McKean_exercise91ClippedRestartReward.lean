-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.exercise91ClippedRestartReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:53:49.803393+00:00
-- url     : https://prove2.me/submissions/a20e230f-1487-484d-b3af-719d62166919

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Filter
set_option autoImplicit false

/-- The signed weak-passage reward can be clipped below the barrier on
the raw path space. At or above the barrier, restarting the clock averages
the exponential correction to the ordinary payoff. -/
theorem solution {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (J : A → ℝ) (hJM : AEMeasurable J μ) (hJ : ∀ᵐ p ∂μ, J p ≤ 0)
    (a m : ℝ) (hm : 0 < m) (hmJ : (∫ p, Real.exp (J p) ∂μ) = m) :
    let g := fun y : ℝ => 1 - Real.exp (min y (-a)) / m
    Measurable g ∧
    (∀ y, ‖g y‖ ≤ 1 + Real.exp (-a) / m) ∧
    (∀ u ≥ a, (∫ p, g (-u + J p) ∂μ) = 1 - Real.exp (-u)) := by
  intro g
  have hExp : Integrable (fun p => Real.exp (J p)) μ :=
    (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.measurable.comp_aemeasurable hJM).aestronglyMeasurable
      (hJ.mono fun p hp => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr hp)
  refine ⟨measurable_const.sub ((Real.continuous_exp.measurable.comp (measurable_id.min measurable_const)).div
    measurable_const), ?_, ?_⟩
  · intro y
    apply (norm_sub_le _ _).trans
    simp only [Real.norm_eq_abs, abs_one, abs_of_pos (div_pos (Real.exp_pos _) hm)]
    exact add_le_add_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (min_le_right _ _)) hm.le) _
  · intro u hu
    have hEq : (fun p => g (-u + J p)) =ᵐ[μ]
        (fun p => 1 - (Real.exp (-u)/m) * Real.exp (J p)) := by
      filter_upwards [hJ] with p hp
      have hle : -u + J p ≤ -a := (add_le_of_nonpos_right hp).trans (neg_le_neg hu)
      simp only [g, min_eq_left hle, Real.exp_add]
      ring
    rw [integral_congr_ae hEq, integral_sub (integrable_const _) (hExp.const_mul _),
      integral_const_mul, hmJ, integral_const]
    simp [div_mul_cancel₀ _ hm.ne']

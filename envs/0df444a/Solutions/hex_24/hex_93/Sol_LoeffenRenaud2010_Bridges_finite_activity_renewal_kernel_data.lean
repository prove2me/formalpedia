-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_activity_renewal_kernel_data
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:49:36.209644+00:00
-- url     : https://prove2.me/submissions/6959bab8-5fe9-464a-8d6e-b460491d3584

import Theorems.hex_43.hex_a3.Thm_LoeffenRenaud2010_Bridges_log_convex_renewal_kernel
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 < c)
    (hν : ν (Iio (0 : ℝ)) < ⊤)
    (ht : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    let f := fun x => (q + LoeffenRenaud2010.jumpTail ν x) / c
    LoeffenRenaud2010.LogConvex f ∧
    Measurable (fun x : ℝ => if 0 < x then f x else 0) ∧
    (∃ M, ∀ x > (0 : ℝ), f x ≤ M) ∧
    (∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)) := by
  let f := fun x => (q + LoeffenRenaud2010.jumpTail ν x) / c
  have H := LoeffenRenaud2010.Bridges.log_convex_renewal_kernel (LoeffenRenaud2010.jumpTail ν) q c hq hc ht
  have hC : ContinuousOn f (Ioi 0) := by
    rcases H with h0 | ⟨hp,hlog⟩
    · exact continuousOn_const.congr (fun _ hx => h0 _ hx)
    · apply (Real.continuous_exp.comp_continuousOn (hlog.continuousOn isOpen_Ioi)).congr
      intro x hx
      exact (Real.exp_log (hp x hx)).symm
  have hm : Measurable ((Ioi (0 : ℝ)).indicator f) :=
    hC.measurable_piecewise continuousOn_const measurableSet_Ioi
  let D := (q+(ν (Iio (0 : ℝ))).toReal)/c
  have hD (x : ℝ) (hx : 0 < x) : f x ≤ D := by
    apply div_le_div_of_nonneg_right _ hc.le
    apply add_le_add_right
    exact ENNReal.toReal_mono hν.ne
      (measure_mono (Iio_subset_Iio (neg_nonpos.mpr hx.le)))
  have hf (x : ℝ) : 0 ≤ f x := div_nonneg
    (add_nonneg hq ENNReal.toReal_nonneg) hc.le
  refine ⟨H, hm, ⟨D,hD⟩, ⟨0,fun l hl => ?_⟩⟩
  let r (x : ℝ) := Real.exp (-l*x)
  have hr : IntegrableOn r (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0
  have hmr : Measurable r := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id) : Continuous r).measurable
  have hfm : AEStronglyMeasurable (fun x => r x * f x) (volume.restrict (Ioi 0)) := by
    apply (hmr.mul hm).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [Set.indicator_of_mem hx]
  refine (hr.const_mul D).mono' hfm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf x)),mul_comm D]
  exact mul_le_mul_of_nonneg_left (hD x hx) (Real.exp_nonneg _)

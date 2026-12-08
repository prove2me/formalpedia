-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_continuous_positive_ae_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:29.406774+00:00
-- url     : https://prove2.me/submissions/fdef2da8-a558-4169-bda5-0ee430636250

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (R : ℝ → ℝ)
    (hR : ∀ x > 0, ContinuousWithinAt R (Ici x) x)
    (hAe : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)), R t = 0) :
    ∀ x > 0, R x = 0 := by
  intro x hx
  by_contra hne
  have he : 0 < |R x| := abs_pos.mpr hne
  obtain ⟨δ,hδ,hC⟩ := Metric.continuousWithinAt_iff.mp (hR x hx) |R x| he
  have hsub : Ioo x (x+δ) ⊆ {t | R t ≠ 0} := by
    intro t ht hzero
    have hdist : dist t x < δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
    have HH := hC (show t ∈ Ici x from ht.1.le) hdist
    rw [hzero,Real.dist_eq,zero_sub,abs_neg] at HH
    exact (not_lt_of_ge le_rfl) HH
  have hNull : ((volume : Measure ℝ).restrict (Ioi 0)) (Ioo x (x+δ)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hAe)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo x (x+δ) ⊆ Ioi 0 from fun _ ht => hx.trans ht.1),
    Real.volume_Ioo] at hNull
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < x+δ-x)).ne' hNull

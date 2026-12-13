-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactProductIntegralLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:07.130551+00:00
-- url     : https://prove2.me/submissions/08e8e4b3-d979-40ff-b793-556d66c4a57f

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (a b C D : ℝ)
    (hab : a ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hFm : ∀ n, Measurable (F n)) (hGm : ∀ n, Measurable (G n))
    (hF : ∀ z ∈ Icc a b, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hG : ∀ z ∈ Icc a b, Tendsto (fun n => G n z) atTop (𝓝 (g z)))
    (hFbound : ∀ᶠ n in atTop, ∀ z ∈ Icc a b, ‖F n z‖ ≤ C)
    (hGbound : ∀ᶠ n in atTop, ∀ z ∈ Icc a b, ‖G n z‖ ≤ D) :
    Tendsto (fun n => ∫ z in a..b,F n z*G n z) atTop (𝓝 (∫ z in a..b,f z*g z)) := by
  simp only [intervalIntegral.integral_of_le hab]
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*D)
  · exact Eventually.of_forall fun n => ((hFm n).mul (hGm n)).aestronglyMeasurable
  · filter_upwards [hFbound,hGbound] with n hf hg
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
    rw [norm_mul]
    exact mul_le_mul (hf z ⟨hz.1.le,hz.2⟩) (hg z ⟨hz.1.le,hz.2⟩) (norm_nonneg _) hC
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
    exact (hF z ⟨hz.1.le,hz.2⟩).mul (hG z ⟨hz.1.le,hz.2⟩)

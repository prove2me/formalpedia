-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45LocalThresholdIntegralLeftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:37.49515+00:00
-- url     : https://prove2.me/submissions/302128e1-b076-4c7e-a5eb-f1fb96cf1587

import Theorems.hex_b7.hex_36.Thm_Kyprianou_Ch04_exercise45StrictThresholdIntegralLeftV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Localised strict threshold integrals approach the closed threshold from below. -/
theorem solution {E : Type} [MeasurableSpace E] (μ : Measure E)
    (D : Set E) (hD : MeasurableSet D) (x g : E → ℝ)
    (hx : Measurable x) (hg : Measurable g) (c a K : ℝ) (hca : c < a)
    (hfin : μ (D ∩ {z | c < x z}) < ⊤)
    (hbound : ∀ z ∈ D, ‖g z‖ ≤ K) :
    Tendsto (fun r : ℝ => ∫ z in D ∩ {z | r < x z}, g z ∂μ)
      (nhdsWithin a (Iio a)) (nhds (∫ z in D ∩ {z | a ≤ x z}, g z ∂μ)) := by
  let B := D ∩ {z | c < x z}
  have hB : MeasurableSet B := hD.inter (measurableSet_lt measurable_const hx)
  letI : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hfin.ne
  have hi : Integrable g (μ.restrict B) := by
    apply Integrable.of_bound hg.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem hB] with z hz
    exact hbound z hz.1
  have hd := Kyprianou.Ch04.exercise45StrictThresholdIntegralLeftV1 (μ.restrict B) x g hx hi a
  have he (r : ℝ) (hr : c < r) :
      (∫ z in {z | r < x z}, g z ∂(μ.restrict B)) = ∫ z in D ∩ {z | r < x z}, g z ∂μ := by
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const hx)]
    have hs : {z | r < x z} ∩ B = D ∩ {z | r < x z} := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,hr.trans hz.2⟩⟩
    rw [hs]
  have hma : MeasurableSet {z | a ≤ x z} := measurableSet_le measurable_const hx
  have hG : (∫ z in {z | a ≤ x z}, g z ∂(μ.restrict B)) = ∫ z in D ∩ {z | a ≤ x z}, g z ∂μ := by
    rw [Measure.restrict_restrict hma]
    have hs : {z | a ≤ x z} ∩ B = D ∩ {z | a ≤ x z} := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,hca.trans_le hz.2⟩⟩
    rw [hs]
  rw [hG] at hd
  apply hd.congr'
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hca)] with r hr
  exact he r hr

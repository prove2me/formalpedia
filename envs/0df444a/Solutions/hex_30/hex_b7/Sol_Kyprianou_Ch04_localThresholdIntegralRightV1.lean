-- Prove2me | solution 1 for Kyprianou.Ch04.localThresholdIntegralRightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:22:28.867563+00:00
-- url     : https://prove2.me/submissions/5a48e7a9-0bfd-4242-bec7-114408e937b8

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_81.hex_5d.Thm_Kyprianou_Ch04_strictThresholdIntegralRightV1
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Localise the threshold to a finite lower band. -/
theorem solution {E : Type} [MeasurableSpace E] (μ : Measure E)
    (D : Set E) (hD : MeasurableSet D) (x g : E → ℝ)
    (hx : Measurable x) (hg : Measurable g) (c a K : ℝ) (hca : c < a)
    (hfin : μ (D ∩ {z | c < x z}) < ⊤)
    (hbound : ∀ z ∈ D, ‖g z‖ ≤ K) :
    ContinuousWithinAt (fun r : ℝ => ∫ z in D ∩ {z | r < x z}, g z ∂μ) (Ici a) a := by
  let B := D ∩ {z | c < x z}
  have hB : MeasurableSet B := hD.inter (measurableSet_lt measurable_const hx)
  letI : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hfin.ne
  have hi : Integrable g (μ.restrict B) := by
    apply Integrable.of_bound hg.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem hB] with z hz
    exact hbound z hz.1
  have h := Kyprianou.Ch04.strictThresholdIntegralRightV1 (μ.restrict B) x g hx hi a
  have he (r : ℝ) (hr : a ≤ r) :
      (∫ z in {z | r < x z}, g z ∂(μ.restrict B)) =
      ∫ z in D ∩ {z | r < x z}, g z ∂μ := by
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const hx)]
    have hs : {z | r < x z} ∩ B = D ∩ {z | r < x z} := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,hca.trans (hr.trans_lt hz.2)⟩⟩
    rw [hs]
  rw [ContinuousWithinAt] at h ⊢
  rw [← he a le_rfl]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ici a) (a := a)] with r hr
  exact he r hr

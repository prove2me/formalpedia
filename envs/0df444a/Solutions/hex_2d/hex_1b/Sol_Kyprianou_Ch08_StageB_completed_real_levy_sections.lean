-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.completed_real_levy_sections
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:31.951313+00:00
-- url     : https://prove2.me/submissions/916da22e-e6a7-4174-9734-7129b490f77d

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

/-- Completing the sample-space measure preserves the real Lévy
process and every marginal, and makes its sections measurable. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    let C := NullMeasurableSpace Ω P
    let Y : ℝ≥0 → C → ℝ := fun t w => X t w
    (∀ t, Measurable (Y t)) ∧ IsLevyProcess Y P.completion ∧
    (∀ t, P.completion.map (Y t) = P.map (X t)) := by
  intro C Y
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := by
    have h := (hX.stationary_increments 0 t).aemeasurable_snd
    change AEMeasurable (fun w => X t w - X 0 w) P at h
    simpa only [hX.start_zero, sub_zero] using h
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hXm t).nullMeasurable.measurable'
  have hmap (f : Ω → ℝ) (hf : AEMeasurable f P) :
      P.completion.map (fun w : C => f w) = P.map f := by
    ext s hs
    rw [Measure.map_apply (hf.nullMeasurable.measurable') hs, Measure.map_apply_of_aemeasurable hf hs]
    rfl
  refine ⟨hYm, ⟨hX.start_zero, ?_, ?_, hX.cadlag_ae⟩, fun t => hmap (X t) (hXm t)⟩
  · intro n ts hts
    have h := hX.indep_increments n ts hts
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s sets hs
    exact h.measure_inter_preimage_eq_mul s hs
  · intro s t
    have h := hX.stationary_increments s t
    refine ⟨h.aemeasurable_fst.nullMeasurable.measurable'.aemeasurable,
      h.aemeasurable_snd.nullMeasurable.measurable'.aemeasurable, ?_⟩
    exact (hmap _ h.aemeasurable_fst).trans (h.map_eq.trans (hmap _ h.aemeasurable_snd).symm)

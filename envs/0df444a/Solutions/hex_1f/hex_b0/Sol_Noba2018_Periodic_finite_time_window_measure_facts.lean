-- Prove2me | solution 1 for Noba2018.Periodic.finite_time_window_measure_facts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:36:31.198117+00:00
-- url     : https://prove2.me/submissions/0023ad5f-897a-4079-8dd7-c7dca17d8282

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false


/-- Lebesgue time restricted to a nonnegative horizon, viewed as a measure on
nonnegative reals. Its tail after s has length (H−s)⁺, and zero has no atom. -/
theorem solution (H : ℝ≥0) :
    let M := ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal
    M {0} = 0 ∧ (∀ s : ℝ≥0, M (Ioi s) = (H-s : ℝ≥0)) ∧
    M univ = (H : ℝ≥0∞) := by
  intro M
  refine ⟨?_,?_,?_⟩
  · have hs : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) ∩ Icc (0 : ℝ) (H : ℝ) = {0} := by
      ext t
      simp only [mem_inter_iff, mem_preimage,mem_singleton_iff,mem_Icc,Real.toNNReal_eq_zero]
      constructor
      · rintro ⟨h₁,h₂,_⟩
        exact le_antisymm h₁ h₂
      · rintro rfl
        exact ⟨le_rfl,le_rfl,H.2⟩
    change (((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal) {0} = 0
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _)),hs]
    simp
  · intro s
    have hs : Real.toNNReal ⁻¹' Ioi s ∩ Icc (0 : ℝ) (H : ℝ) = Ioc (s : ℝ) (H : ℝ) := by
      ext t
      simp only [mem_inter_iff,mem_preimage,mem_Ioi,Real.lt_toNNReal_iff_coe_lt,mem_Icc,mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,s.2.trans h.1.le,h.2⟩⟩
    change (((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal) (Ioi s) = _
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
      Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioi), hs, Real.volume_Ioc]
    simpa using ENNReal.ofReal_sub (H : ℝ) (q := (s : ℝ)) s.2
  · change (((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal) univ = _
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]
    simp [Real.volume_Icc]



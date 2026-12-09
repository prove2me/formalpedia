-- Prove2me | solution 1 for Noba2021.Bridges.exteriorAbsoluteMomentIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:59:04.742336+00:00
-- url     : https://prove2.me/submissions/a318c65b-45de-48d9-a2d7-a58db05e74ee

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ) (r : ℝ) (hr : 0 < r)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    IntegrableOn (fun z : ℝ => 1+|z|) {z : ℝ | r ≤ |z|} μ := by
  let S := {z : ℝ | r ≤ |z|}
  let A := {z : ℝ | 1 ≤ |z|}
  have hAm : MeasurableSet A := measurableSet_le measurable_const measurable_abs
  have hf : IsFiniteMeasure (μ.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hν.measure_setOf_abs_ge_lt_top hr
  letI := hf
  suffices hh : Integrable (fun z : ℝ => |z|) (μ.restrict S) from (integrable_const _).add hh
  rw [← integrableOn_univ, ← union_compl_self A, integrableOn_union]
  refine ⟨hbig.mono_measure Measure.restrict_le_self,?_⟩
  have hC : IsFiniteMeasure ((μ.restrict S).restrict Aᶜ) := inferInstance
  refine (integrable_const (1:ℝ)).mono' measurable_abs.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hAm.compl] with z hz
  have hz' : ¬ 1 ≤ |z| := hz
  simpa using (lt_of_not_ge hz').le

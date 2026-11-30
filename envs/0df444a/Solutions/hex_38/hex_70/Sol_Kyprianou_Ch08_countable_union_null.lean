-- Prove2me | solution 1 for Kyprianou.Ch08.countable_union_null
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:33:17.242986+00:00
-- url     : https://prove2.me/submissions/deeea3d5-7b8d-42d4-82b8-8fa310f498fe

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Set Filter

theorem solution : ∀ {α : Type} [MeasurableSpace α] {ι : Sort*} [Countable ι] (μ : Measure α)
    (s : ι → Set α) (h : ∀ i, μ (s i) = 0), μ (⋃ i, s i) = 0 := by
  intro α _ ι _ μ s h
  exact measure_iUnion_null h

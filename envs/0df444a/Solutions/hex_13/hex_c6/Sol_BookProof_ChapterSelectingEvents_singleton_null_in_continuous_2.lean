-- Prove2me | solution 2 for BookProof.ChapterSelectingEvents.singleton_null_in_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:41.906538+00:00
-- url     : https://prove2.me/submissions/ba202ca6-7ebf-4f59-9214-8feb230cd906

-- Generated from ChapterSelectingEvents.lean — theorem BookProof.ChapterSelectingEvents.singleton_null_in_continuous
import Mathlib
import Definitions.hex_a9.hex_e1.Def_ChapterSelectingEvents
open BookProof.ChapterSelectingEvents


open scoped BigOperators
open MeasureTheory ProbabilityTheory


variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NullSingletonClass μ] (x : α) : μ {x} = 0 := by 
  first | continuity | measurability | simp

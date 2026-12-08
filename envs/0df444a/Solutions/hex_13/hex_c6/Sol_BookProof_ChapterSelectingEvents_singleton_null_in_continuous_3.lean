-- Prove2me | solution 3 for BookProof.ChapterSelectingEvents.singleton_null_in_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:17.577702+00:00
-- url     : https://prove2.me/submissions/d894fe93-c941-4e2c-8a25-23db58489d87

-- Generated from ChapterSelectingEvents.lean — theorem BookProof.ChapterSelectingEvents.singleton_null_in_continuous
import Mathlib
import Definitions.hex_a9.hex_e1.Def_ChapterSelectingEvents
open BookProof.ChapterSelectingEvents


open scoped BigOperators
open MeasureTheory ProbabilityTheory


variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NullSingletonClass μ] (x : α) : μ {x} = 0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop

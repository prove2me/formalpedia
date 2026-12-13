-- Prove2me | solution 2 for BookProof.LocalityConstraint.measurableSet_graphSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.254387+00:00
-- url     : https://prove2.me/submissions/1b523ef2-0142-41ba-b772-f89d087d81f6

-- Generated from ChapterLocalityConstraintNull.lean — theorem BookProof.LocalityConstraint.measurableSet_graphSet
import Mathlib
import Definitions.hex_5b.hex_9a.Def_ChapterLocalityConstraintNull
open BookProof.LocalityConstraint



open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α]
theorem solution {f : α → ℝ} (hf : Measurable f) :
    MeasurableSet (graphSet f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold graphSet; first | fun_prop | continuity | measurability | simp_all | aesop)

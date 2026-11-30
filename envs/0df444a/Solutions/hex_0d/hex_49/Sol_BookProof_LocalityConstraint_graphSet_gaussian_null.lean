-- Prove2me | solution 1 for BookProof.LocalityConstraint.graphSet_gaussian_null
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:40:19.82468+00:00
-- url     : https://prove2.me/submissions/07ed396f-1ca7-4ce5-94e9-f6726b28bcc8

-- Generated from ChapterLocalityConstraintNull.lean — solution of BookProof.LocalityConstraint.graphSet_gaussian_null
import Mathlib
import Definitions.hex_5b.hex_9a.Def_ChapterLocalityConstraintNull
import Theorems.hex_93.hex_bd.Thm_BookProof_LocalityConstraint_graphSet_null
open BookProof.LocalityConstraint




open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α]

variable {α : Type*} [MeasurableSpace α]

set_option maxHeartbeats 1000000 in
theorem solution (m₁ m₂ : ℝ) (v₁ : ℝ≥0) (v₂ : ℝ≥0) (hv₂ : v₂ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)) (graphSet f) = 0 := by

  have : NullSingletonClass (gaussianReal m₂ v₂) := nullSingletonClass_gaussianReal hv₂
  exact graphSet_null _ _ hf

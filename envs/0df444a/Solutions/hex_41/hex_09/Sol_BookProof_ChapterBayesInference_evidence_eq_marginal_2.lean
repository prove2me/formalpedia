-- Prove2me | solution 2 for BookProof.ChapterBayesInference.evidence_eq_marginal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:41.036357+00:00
-- url     : https://prove2.me/submissions/a82efb73-354c-4bfc-970b-a8b8e1c3d738

-- Generated from ChapterBayesInference.lean — theorem BookProof.ChapterBayesInference.evidence_eq_marginal
import Mathlib
import Definitions.hex_54.hex_63.Def_ChapterBayesInference
open BookProof.ChapterBayesInference


open scoped BigOperators


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

variable {prior : X → ℝ} {L : X → Y → ℝ}

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem solution (y : Y) : evidence prior L y = ∑ x, joint prior L x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

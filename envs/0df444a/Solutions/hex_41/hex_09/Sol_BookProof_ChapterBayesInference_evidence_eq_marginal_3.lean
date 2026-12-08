-- Prove2me | solution 3 for BookProof.ChapterBayesInference.evidence_eq_marginal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:13.996541+00:00
-- url     : https://prove2.me/submissions/5a708f06-bdef-4272-81f3-7d007f743f62

-- Generated from ChapterBayesInference.lean — theorem BookProof.ChapterBayesInference.evidence_eq_marginal
import Mathlib
import Definitions.hex_54.hex_63.Def_ChapterBayesInference
open BookProof.ChapterBayesInference


open scoped BigOperators


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

variable {prior : X → ℝ} {L : X → Y → ℝ}

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem solution (y : Y) : evidence prior L y = ∑ x, joint prior L x y := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evidence; try unfold prior; try unfold joint; first | rfl | ring | abel | norm_num | simp_all | grind)

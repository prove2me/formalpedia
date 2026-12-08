-- Prove2me | solution 3 for BookProof.ChapterSoftmaxFluctuation.scoreSoftmax_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:34.761005+00:00
-- url     : https://prove2.me/submissions/0e8a6bd4-2075-4c06-bd7d-ed1747261c72

-- Generated from ChapterSoftmaxFluctuation.lean — theorem BookProof.ChapterSoftmaxFluctuation.scoreSoftmax_eq_div
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}
theorem solution (beta : ℝ) (s : Fin m → ℝ) (j : Fin m) :
    scoreSoftmax beta s j = Real.exp (beta * s j) / partition beta s := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scoreSoftmax; try unfold beta; try unfold Real.exp; first | rfl | omega | ring | norm_num | simp_all | grind)

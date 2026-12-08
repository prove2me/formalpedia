-- Prove2me | solution 2 for LiCriterion.sq_sub_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:14.351482+00:00
-- url     : https://prove2.me/submissions/7053a3fb-ce09-4f2e-99af-b93a4587ed4c

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real
theorem solution (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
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

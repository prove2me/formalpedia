-- Prove2me | solution 3 for Csg.skirmishK_hide_run_wait
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:35.110699+00:00
-- url     : https://prove2.me/submissions/8d75c432-ccca-49bc-9d76-4f02bddea58f

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .run .wait = PMF.pure .home := by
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
  | (try unfold skirmishCSG.K; try unfold run; try unfold wait; first | rfl | ring | abel | norm_num | simp_all | grind)

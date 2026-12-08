-- Prove2me | solution 3 for Csg.skirmishK_home
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:18.656048+00:00
-- url     : https://prove2.me/submissions/e9eda405-70d3-434f-aaa6-9d4ea9b440d3

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution (a1 : SoldierMove) (a2 : SniperMove) :
    skirmishCSG.K .home a1 a2 = PMF.pure .hide := by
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
  | (try unfold skirmishCSG.K; try unfold PMF.pure; first | rfl | ring | abel | norm_num | simp_all | grind)

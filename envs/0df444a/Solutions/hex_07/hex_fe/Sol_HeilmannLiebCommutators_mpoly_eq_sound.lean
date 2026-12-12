-- Prove2me | solution 1 for HeilmannLiebCommutators.mpoly_eq_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:07:53.953861+00:00
-- url     : https://prove2.me/submissions/a139d661-80a0-4a86-8c5c-e24f8ca72545

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_53.hex_24.Thm_HeilmannLiebCommutators_evalMP_normE

open HeilmannLiebCommutators

theorem solution (e1 e2 : PExpr) (h : normE e1 = normE e2) (env : Nat → Int) :
    evalE env e1 = evalE env e2 := by
  rw [← evalMP_normE env e1, ← evalMP_normE env e2, h]

-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_powPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:27:40.68783+00:00
-- url     : https://prove2.me/submissions/e67ea533-b81c-44f1-b812-b0f466646cb9

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_74.hex_18.Thm_WignerRenyiHermite_evalPoly_mulPoly
import Theorems.hex_3e.hex_65.Thm_WignerRenyiHermite_zEval_zOfNat

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (p : Poly) (n : Nat) :
    evalPoly env (powPoly p n) = (evalPoly env p) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalMon, monOne, zEval_zOfNat]
  | succ k ih => simp only [powPoly, evalPoly_mulPoly, ih, Int.pow_succ]

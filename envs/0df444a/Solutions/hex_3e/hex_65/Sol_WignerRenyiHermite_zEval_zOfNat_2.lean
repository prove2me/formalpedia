-- Prove2me | solution 2 for WignerRenyiHermite.zEval_zOfNat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:23:29.027252+00:00
-- url     : https://prove2.me/submissions/76e73112-ee81-473b-87ae-dc9344695ea1

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (n : Nat) : zEval (zOfNat n) = (n : Int) := by
  simp [zEval, zOfNat]

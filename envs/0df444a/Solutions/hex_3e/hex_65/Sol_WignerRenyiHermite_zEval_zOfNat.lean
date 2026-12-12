-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zOfNat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:20:50.461642+00:00
-- url     : https://prove2.me/submissions/c0f940ed-cd43-4fc6-9ea6-49ff8732ee6c

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (n : Nat) : zEval (zOfNat n) = (n : Int) := by
  simp [zEval, zOfNat]

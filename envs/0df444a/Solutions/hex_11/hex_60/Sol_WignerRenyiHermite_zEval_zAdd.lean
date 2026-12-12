-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zAdd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:20:28.81614+00:00
-- url     : https://prove2.me/submissions/4c54c7d2-6729-48ee-b5e3-ca088df8e3fe

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a b : ZPair) : zEval (zAdd a b) = zEval a + zEval b := by
  simp only [zEval, zAdd]; omega

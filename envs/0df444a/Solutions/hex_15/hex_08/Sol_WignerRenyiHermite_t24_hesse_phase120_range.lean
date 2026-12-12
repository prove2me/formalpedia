-- Prove2me | solution 1 for WignerRenyiHermite.t24_hesse_phase120_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:22:57.850458+00:00
-- url     : https://prove2.me/submissions/15a7e3db-8ae3-4988-9645-56ca5882feba

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    16 ≤ 19 + 3 * c ∧ 19 + 3 * c ≤ 22 := by omega

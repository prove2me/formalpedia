-- Prove2me | solution 1 for MatroidHStarCore.k3_n6_midpoint_lt_minus2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:32:47.533492+00:00
-- url     : https://prove2.me/submissions/c8ed2a56-1c1d-4bc3-8451-756dc880a22c

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) (hlam : lam ≤ 4) :
    -(14 - lam) < -4 := by omega

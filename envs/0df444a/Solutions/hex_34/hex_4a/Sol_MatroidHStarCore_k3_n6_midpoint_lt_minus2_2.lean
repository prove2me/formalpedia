-- Prove2me | solution 2 for MatroidHStarCore.k3_n6_midpoint_lt_minus2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:35:00.390479+00:00
-- url     : https://prove2.me/submissions/9b65a4c7-dade-4248-b25a-a062a7646feb

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) (hlam : lam ≤ 4) :
    -(14 - lam) < -4 := by
  omega

-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t13_chang_vs_t8_order28
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:29:20.528311+00:00
-- url     : https://prove2.me/submissions/3f33a5dc-e209-4989-8755-c8000a7d6e60

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution :
    6 + 15 + 6 + 1 = 28 ∧ 8 + 12 + 7 + 1 = 28 := by decide

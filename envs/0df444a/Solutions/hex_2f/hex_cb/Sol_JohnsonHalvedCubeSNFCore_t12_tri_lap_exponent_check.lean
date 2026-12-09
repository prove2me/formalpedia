-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t12_tri_lap_exponent_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:29:04.083799+00:00
-- url     : https://prove2.me/submissions/1b013d75-8d21-4b63-9ade-ec46b7939d76

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution :
    4 + 1 + 1 + 3 + 1 = 10 ∧
    4 + 2 + 4 + 4 + 1 = 15 ∧
    6 + 1 + 8 + 5 + 1 = 21 ∧
    6 + 2 + 13 + 6 + 1 = 28 ∧
    8 + 1 + 19 + 7 + 1 = 36 := by decide

-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t10_bipyr_d_odd_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:33:09.561423+00:00
-- url     : https://prove2.me/submissions/8640965e-e4da-4097-b0c7-b00d905d2763

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    4 * (5 - 4) = 4 ∧ 4 * (7 - 4) = 12 ∧ 4 * (9 - 4) = 20 ∧
    4 * (11 - 4) = 28 ∧ 4 * (15 - 4) = 44 ∧ 4 * (17 - 4) = 52 := by decide

-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t11_bipyr_d_even_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:33:26.321155+00:00
-- url     : https://prove2.me/submissions/5a3e7bbd-a338-4917-88eb-213cb2b925e3

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    6 * (6 - 4) = 12 ∧ 10 * (10 - 4) = 60 ∧ 14 * (14 - 4) = 140 ∧
    8 * (8 - 4) / 4 = 8 ∧ 12 * (12 - 4) / 4 = 24 ∧ 16 * (16 - 4) / 4 = 48 := by decide

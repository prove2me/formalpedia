-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t05_double_hub_even_tau_products
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:31:50.662937+00:00
-- url     : https://prove2.me/submissions/ad8310a8-2388-4eea-b6a3-c1c1c04cde0c

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    24 * 24 = 6 * 6 * chebU2 2 ^ 2 ∧
    15 * 720 = 6 * 8 * chebU2 3 ^ 2 ∧
    112 * 1680 = 6 * 10 * chebU2 4 ^ 2 ∧
    5 * 40545 * 973080 = 6 * 20 * chebU2 9 ^ 2 := by decide

-- Prove2me | solution 1 for OddDoubledOddSNFCore.t11_o3_snf_ranks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:22:03.945744+00:00
-- url     : https://prove2.me/submissions/16128701-c3fb-4171-8304-3daabf9445e4

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    6 + 3 + 1 = binom 5 2 ∧
    5 + 1 + 3 + 1 = binom 5 2 ∧
    4 + 2 + 4 = binom 5 2 := by decide

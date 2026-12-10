-- Prove2me | solution 1 for OddDoubledOddSNFCore.t07_top_invariant_sequence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:21:01.534691+00:00
-- url     : https://prove2.me/submissions/16b27687-4912-48d1-a574-c363da8f3ae9

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    topInvarD2O 3 = 10 ∧
    topInvarD2O 4 = 14 ∧
    topInvarD2O 5 = 18 ∧
    topInvarD2O 6 = 22 := by decide

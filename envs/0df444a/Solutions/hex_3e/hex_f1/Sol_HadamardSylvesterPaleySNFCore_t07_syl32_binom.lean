-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t07_syl32_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:56:43.523002+00:00
-- url     : https://prove2.me/submissions/af3cf631-2a03-42b5-a05c-06f9af9f4c2e

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    binom 5 0 + binom 5 1 + binom 5 2 + binom 5 3 + binom 5 4 + binom 5 5 = 32 := by decide

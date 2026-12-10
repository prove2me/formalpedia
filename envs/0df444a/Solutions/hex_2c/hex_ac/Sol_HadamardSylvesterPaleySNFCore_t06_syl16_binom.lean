-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t06_syl16_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:56:26.918278+00:00
-- url     : https://prove2.me/submissions/157676cb-1afb-4605-bb67-a844745c88b5

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    binom 4 0 + binom 4 1 + binom 4 2 + binom 4 3 + binom 4 4 = 16 := by decide

-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t13_syl16_vs_tw1_lap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:58:07.481995+00:00
-- url     : https://prove2.me/submissions/f755a461-6b4f-4a3c-9c02-296b009a6ebb

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (12 + 12 + 8 + 2 + 13 + 15 + 1 + 1 : Nat) = hadGraphOrder 16 ∧
    (14 + 8 + 10 + 2 + 13 + 15 + 1 + 1 : Nat) = hadGraphOrder 16 := by decide

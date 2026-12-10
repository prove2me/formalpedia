-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t10_abelianization_n_ranks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:12:48.194243+00:00
-- url     : https://prove2.me/submissions/bfdff264-ff68-41a4-89a0-27b1a60eb150

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    (3 * 4 - 2 - 1 = 9) ∧
    (3 * 4 - 2 - 2 = 8) ∧
    (3 * 6 - 2 - 1 = 15) ∧
    (3 * 8 - 2 - 2 = 20) := by decide

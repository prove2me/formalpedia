-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t12_complete_net_f3_f4_f5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:13:16.418418+00:00
-- url     : https://prove2.me/submissions/23273e67-7c67-47f8-b253-442b303106d9

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    (1 + 7 + 1 = 9 ∧ 8 + 1 = 9) ∧
    (1 + 14 + 1 = 16 ∧ 15 + 1 = 16) ∧
    (1 + 23 + 1 = 25 ∧ 24 + 1 = 25) := by decide

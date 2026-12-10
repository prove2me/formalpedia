-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t06_n4_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:11:41.28854+00:00
-- url     : https://prove2.me/submissions/7271ce9a-fd4d-43c5-af8f-4ccb875a88f1

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    distUnitExp 4 = 6 ∧ distMidExp 4 = 9 ∧ distTopFactor 4 = 21 ∧
    (6 + 1 + 2 + 2 + 4 + 1 : Nat) = 16 ∧
    (6 + 3 + 2 + 4 + 1 : Nat) = 16 := by decide

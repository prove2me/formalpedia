-- Prove2me | solution 1 for LiebMarcus.thm_marcus3_equality_simplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:40:57.86936+00:00
-- url     : https://prove2.me/submissions/96533897-a51e-40cf-975a-af279c301a03

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let H : List (List Int) := [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    permInt H = 12 ∧ 3 * (permInt H - 8) = 2 * 2 * 3 := by decide

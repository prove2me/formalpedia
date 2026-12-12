-- Prove2me | solution 2 for LiebMarcus.thm_marcus3_equality_simplex
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:44:52.351173+00:00
-- url     : https://prove2.me/submissions/9036ecaf-b8f9-48a7-a3e1-3aa0ddcd9dac

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let H : List (List Int) := [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    permInt H = 12 ∧ 3 * (permInt H - 8) = 2 * 2 * 3 := by
  decide

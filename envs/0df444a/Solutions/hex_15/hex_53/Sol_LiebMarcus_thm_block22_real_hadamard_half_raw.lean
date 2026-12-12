-- Prove2me | solution 1 for LiebMarcus.thm_block22_real_hadamard_half_raw
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:46:55.069628+00:00
-- url     : https://prove2.me/submissions/67f5c5df-5bc4-465a-a368-09ecf802b304

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let d2 : S2Int := ⟨2, 0⟩
    let z0 : S2Int := ⟨0, 0⟩
    let sp : S2Int := ⟨0, 1⟩
    let sm : S2Int := ⟨0, -1⟩
    let H : List (List S2Int) :=
      [ [d2, z0, sp, sp],
        [z0, d2, sp, sm],
        [sp, sp, d2, z0],
        [sp, sm, z0, d2] ]
    let A : List (List S2Int) := [[d2, z0], [z0, d2]]
    let pH := permS2Int H
    let pA := permS2Int A
    pH.b = 0 ∧ pA.b = 0 ∧ pH.a = 48 ∧ pA.a * pA.a = 16 ∧ 2 * (pH.a - pA.a * pA.a) = 8 * 8 := by
  decide

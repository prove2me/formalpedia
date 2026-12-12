-- Prove2me | solution 1 for LiebMarcus.thm_q3_complex_roots_raw_matrix_4x4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:46:10.305294+00:00
-- url     : https://prove2.me/submissions/547e0c38-cea8-4e83-8fc5-d6c16a0c968a

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let e0 : EInt := ⟨4, 0⟩
    let b1 : EInt := ⟨2, 0⟩
    let b2 : EInt := ⟨0, 2⟩
    let b3 : EInt := ⟨-2, -2⟩
    let c1 : EInt := ⟨2, 0⟩
    let c2 : EInt := ⟨-2, -2⟩
    let c3 : EInt := ⟨0, 2⟩
    let w1 : EInt := ⟨3, 1⟩
    let w2 : EInt := ⟨2, -1⟩
    let H : List (List EInt) :=
      [ [e0, c1, c2, c3],
        [b1, e0, w2, w1],
        [b2, w1, e0, w2],
        [b3, w2, w1, e0] ]
    let C : List (List EInt) :=
      [ [e0, w2, w1],
        [w1, e0, w2],
        [w2, w1, e0] ]
    let pH := permEInt H
    let pC := permEInt C
    pH.b = 0 ∧ pC.b = 0 ∧ pH.a - 4 * pC.a = 72 := by
  decide

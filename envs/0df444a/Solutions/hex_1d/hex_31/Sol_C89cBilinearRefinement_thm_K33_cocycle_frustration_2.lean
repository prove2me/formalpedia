-- Prove2me | solution 2 for C89cBilinearRefinement.thm_K33_cocycle_frustration
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:31:50.514761+00:00
-- url     : https://prove2.me/submissions/8d525742-a3bf-404d-8316-2886be1e08f4

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution
    (s11 s12 s13 s21 s22 s23 s31 s32 s33 : Bool) :
    let c11 := xor (xor s11 s12) (xor s21 s22)
    let c12 := xor (xor s12 s13) (xor s22 s23)
    let c21 := xor (xor s21 s22) (xor s31 s32)
    let c22 := xor (xor s22 s23) (xor s32 s33)
    let outer := xor (xor s11 s13) (xor s31 s33)
    xor (xor c11 c12) (xor c21 c22) = outer := by
  cases s11 <;> cases s12 <;> cases s13 <;> cases s21 <;> cases s22 <;>
  cases s23 <;> cases s31 <;> cases s32 <;> cases s33 <;> rfl

-- Prove2me | solution 1 for LiebMarcus.int_le_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:36:44.087558+00:00
-- url     : https://prove2.me/submissions/c861117e-1c2c-45ee-9a92-d57b31caa7ec

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  refine Classical.byContradiction fun h => ?_
  have h1 : b + 1 ≤ a := by omega
  have h2 := Int.mul_le_mul h1 h1 (by omega) ha
  have h3 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  omega

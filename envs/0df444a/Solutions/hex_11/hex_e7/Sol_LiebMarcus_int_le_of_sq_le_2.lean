-- Prove2me | solution 2 for LiebMarcus.int_le_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:39:35.751682+00:00
-- url     : https://prove2.me/submissions/8139bc62-67de-4a28-990e-692a41d121e0

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hbad : b < a
  · have h1 : 0 < a - b := by omega
    have h2 : 0 < a + b := by omega
    have hm : 0 < (a - b) * (a + b) := Int.mul_pos h1 h2
    have hid : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    omega
  · omega

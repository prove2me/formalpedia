-- Prove2me | solution 1 for TapeMulV2.gcd_pow2_sub_one_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:03:17.378502+00:00
-- url     : https://prove2.me/submissions/cf23d168-0e36-4827-8ef3-7b72c87e74db

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9d.hex_a3.Thm_TapeMulV2_gcd_pow2_sub_one_sub

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) (hb : 0 < b) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a % b) - 1) (2 ^ b - 1) := by
  by_cases hlt : a < b
  · rw [Nat.mod_eq_of_lt hlt]
  · have hle : b ≤ a := Nat.le_of_not_lt hlt
    have hsub : a - b < a := Nat.sub_lt (Nat.lt_of_lt_of_le hb hle) hb
    rw [gcd_pow2_sub_one_sub a b hle, solution (a - b) b hb]
    have hmod : a % b = (a - b) % b := Nat.mod_eq_sub_mod hle
    rw [hmod]
termination_by a

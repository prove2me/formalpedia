-- Prove2me | solution 2 for OV82.binom_pow2_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:44:22.166485+00:00
-- url     : https://prove2.me/submissions/307bfe7f-1362-4b83-9fbb-d608e114e9b5

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_0c.hex_b6.Thm_OV82_binom_pow2_sub_one_odd

open OV82

theorem solution (a k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ a) :
    binom (2 ^ a) k % 2 = 0 := by
  have hpow_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  cases k with
  | zero => omega
  | succ k' =>
    have hsub : 2 ^ a = (2 ^ a - 1) + 1 := by omega
    rw [hsub]
    change (binom (2 ^ a - 1) k' + binom (2 ^ a - 1) (k' + 1)) % 2 = 0
    have h1 := binom_pow2_sub_one_odd a k' (by omega)
    have h2 := binom_pow2_sub_one_odd a (k' + 1) (by omega)
    omega

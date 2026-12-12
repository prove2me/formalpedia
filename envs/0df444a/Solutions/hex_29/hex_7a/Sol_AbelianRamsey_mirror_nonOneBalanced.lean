-- Prove2me | solution 1 for AbelianRamsey.mirror_nonOneBalanced
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:23:19.538539+00:00
-- url     : https://prove2.me/submissions/d18a046b-be3a-4671-82e7-2db66b185b63

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (h p : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p) :
    blockWt (mirrorS h p) 0 h = p - 1 ∧ blockWt (mirrorS h p) h h = p + 1 := by
  have h0 : mirrorS h p 0 = 0 := by simp [mirrorS]
  have h1 : mirrorS h p h = p - 1 := by
    unfold mirrorS
    rw [Nat.mul_div_cancel_left p (by omega), Nat.mod_eq_of_lt (by omega), if_pos rfl]
  have h2 : mirrorS h p (h + h) = 2 * p := by
    unfold mirrorS
    rw [show h + h = 2 * h by omega, Nat.mod_self, if_neg (by omega),
      show 2 * h * p = 2 * p * h by grind, Nat.mul_div_cancel _ (by omega), Nat.sub_zero]
  unfold blockWt
  rw [Nat.zero_add, h0, h1, h2]
  omega

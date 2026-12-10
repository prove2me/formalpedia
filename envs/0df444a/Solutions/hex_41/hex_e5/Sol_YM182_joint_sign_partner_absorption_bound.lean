-- Prove2me | solution 1 for YM182.joint_sign_partner_absorption_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:30:01.497021+00:00
-- url     : https://prove2.me/submissions/51a9e2bd-0767-4673-bff7-c9ae69f7b830

import Theorems.hex_93.hex_76.Thm_YM182_lt_sub_pos_c
import Theorems.hex_05.hex_f9.Thm_YM182_sub_add_cancel_c

open YM182

theorem solution (a q : Nat) (h : 24 * q < 2 * a) :
    0 < 2 * a - 24 * q ∧ (2 * a - 24 * q) + 24 * q = 2 * a ∧ 2 * a - 24 * q ≤ 2 * a + 8 * q := by
  refine ⟨lt_sub_pos_c (2 * a) (24 * q) h, sub_add_cancel_c (2 * a) (24 * q) (Nat.le_of_lt h), ?_⟩
  have h1 : 2 * a - 24 * q ≤ 2 * a := Nat.sub_le (2 * a) (24 * q)
  exact Nat.le_trans h1 (Nat.le_add_right (2 * a) (8 * q))

-- Prove2me | solution 1 for YM181.add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:15:31.749036+00:00
-- url     : https://prove2.me/submissions/f0d83023-1e2c-4dd1-b9ff-16318caf48bd

import Theorems.hex_71.hex_58.Thm_YM181_add_le_add_left_c

open YM181

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact add_le_add_left_c h c

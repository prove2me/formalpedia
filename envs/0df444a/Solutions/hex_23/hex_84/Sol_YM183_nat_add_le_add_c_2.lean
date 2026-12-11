-- Prove2me | solution 2 for YM183.nat_add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:42:40.147538+00:00
-- url     : https://prove2.me/submissions/8de1ee7d-27aa-4263-9dbb-fc3212da0062

import Theorems.hex_f2.hex_1a.Thm_YM183_nat_add_le_add_left_c
import Theorems.hex_90.hex_7e.Thm_YM183_nat_add_le_add_right_c

open YM183

theorem solution (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right_c a b c h1) (nat_add_le_add_left_c b c d h2)

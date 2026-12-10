-- Prove2me | solution 1 for YM191Core.add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:33:47.084709+00:00
-- url     : https://prove2.me/submissions/cba4dc6a-b3a6-4cd1-a76b-f7adef8dcc76

import Theorems.hex_af.hex_d8.Thm_YM191Core_add_le_add_left_c
import Theorems.hex_94.hex_04.Thm_YM191Core_add_le_add_right_c

open YM191Core

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (add_le_add_right_c c h1) (add_le_add_left_c b h2)

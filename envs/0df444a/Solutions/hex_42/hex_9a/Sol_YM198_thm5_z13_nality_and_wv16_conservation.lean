-- Prove2me | solution 1 for YM198.thm5_z13_nality_and_wv16_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:19:23.556022+00:00
-- url     : https://prove2.me/submissions/2912056b-16b7-471f-a517-f7d5d35c0be5

import Theorems.hex_7f.hex_8f.Thm_YM198_lt_of_sub_succ

open YM198

theorem solution :
    (1 + 2 * 2 < 13) ∧
    (1 + 2 * 3 < 13) ∧
    (1 + 2 * 4 < 13) ∧
    (1 + 2 * 5 < 13) ∧
    (4 + 4 = 8) ∧
    (28 + 28 + 28 * 2 = 112) ∧
    (10069 < 10132) ∧
    (10132 < 10135) ∧
    (10135 < 10153) :=
  ⟨lt_of_sub_succ 5 13 7 rfl,
   lt_of_sub_succ 7 13 5 rfl,
   lt_of_sub_succ 9 13 3 rfl,
   lt_of_sub_succ 11 13 1 rfl,
   rfl, rfl,
   lt_of_sub_succ 10069 10132 62 rfl,
   lt_of_sub_succ 10132 10135 2 rfl,
   lt_of_sub_succ 10135 10153 17 rfl⟩

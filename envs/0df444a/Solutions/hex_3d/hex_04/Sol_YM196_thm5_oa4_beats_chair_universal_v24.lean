-- Prove2me | solution 1 for YM196.thm5_oa4_beats_chair_universal_v24
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:27:06.286024+00:00
-- url     : https://prove2.me/submissions/e5b5ef0a-4c66-42a3-bfa5-8a027d84d7de

import Theorems.hex_a9.hex_15.Thm_YM196_lt_of_sub_succ

open YM196

theorem solution :
    (91 < 3 * 32) ∧
    (286 < 15 * 20) ∧
    (1027 < 15 * 72) ∧
    (849623 < 600 * 1568) :=
  ⟨lt_of_sub_succ 91 96 4 rfl,
   lt_of_sub_succ 286 300 13 rfl,
   lt_of_sub_succ 1027 1080 52 rfl,
   lt_of_sub_succ 849623 940800 91176 rfl⟩

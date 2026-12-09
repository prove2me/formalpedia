-- Prove2me | solution 1 for YM196.thm3_oa4_dobrushin_and_v24_quadratic_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:26:27.535587+00:00
-- url     : https://prove2.me/submissions/309b70a6-eb63-49dc-87bf-6c24bb1f45f3

import Theorems.hex_a9.hex_15.Thm_YM196_lt_of_sub_succ

open YM196

theorem solution :
    (8 * 44 + 16 * 6 + 7 = 455) ∧
    (455 = 5 * 91) ∧
    (4 * 44 + 16 * 6 + 14 = 286) ∧
    (455 + 2 * 286 = 1027) ∧
    (44 * 16 + 6 * 16 + 7 = 807) ∧
    (807 = 3 * 269) ∧
    (286 * 120 + 91 * 600 = 88920) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 16 * 7 * 2833 / 16 + 16 * 7 * 3584 / 16
      = 4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584 = 849623) ∧
    (849623 + 88920 * 58 < 1800 * 58 * 58) ∧
    (15 * 58 < 1027) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   lt_of_sub_succ (849623 + 88920 * 58) (1800 * 58 * 58) 48216 rfl,
   lt_of_sub_succ (15 * 58) 1027 156 rfl⟩

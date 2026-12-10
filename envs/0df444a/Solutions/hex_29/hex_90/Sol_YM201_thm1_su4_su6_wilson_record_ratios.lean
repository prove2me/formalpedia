-- Prove2me | solution 1 for YM201.thm1_su4_su6_wilson_record_ratios
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:38:31.572874+00:00
-- url     : https://prove2.me/submissions/6d9c70dc-4864-4e5d-b570-7ff8731ee6e9

import Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness

open YM201

theorem solution :
    (138 * 57918 < 12791 * 625) /\
    (22 * 60986 < 21 * 63955) /\
    (151 * 52077 < 78670 * 100) /\
    (19 * 29725 < 18 * 31468) :=
  And.intro (lt_of_add_witness 1690 rfl)
  (And.intro (lt_of_add_witness 1362 rfl)
  (And.intro (lt_of_add_witness 3372 rfl)
             (lt_of_add_witness 1648 rfl)))

-- Prove2me | solution 1 for YM201.thm5_su4_su5_su6_gamma_enclosures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:39:44.183018+00:00
-- url     : https://prove2.me/submissions/1d4fec5c-396c-499c-90d8-6acde21b2af0

import Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness

open YM201

theorem solution :
    (3997 * 16 < 12791 * 5) /\
    (3147 * 25 < 78681) /\
    (2622 * 36 < 94404) :=
  And.intro (lt_of_add_witness 2 rfl)
  (And.intro (lt_of_add_witness 5 rfl)
             (lt_of_add_witness 11 rfl))

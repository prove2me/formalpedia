-- Prove2me | solution 1 for UnitaryMultFiniteFree.int_sum_two_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:12:49.301213+00:00
-- url     : https://prove2.me/submissions/929417ab-d561-4743-a739-285479aa3975

import Theorems.hex_fb.hex_d9.Thm_UnitaryMultFiniteFree_int_sq_nonneg

open UnitaryMultFiniteFree

theorem solution (x y : Int) : 0 ≤ x * x + y * y :=
  Int.add_nonneg (int_sq_nonneg x) (int_sq_nonneg y)

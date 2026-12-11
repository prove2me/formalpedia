-- Prove2me | solution 2 for RechtReComplete45.sharp4_sym2_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:32:26.646762+00:00
-- url     : https://prove2.me/submissions/89fd9e44-7334-42e6-8c1f-e31e5bb6bfc7

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 4) :
    n * n * (n - 1) * (n - 2) * (n - 3) > 0 := by
  have h0 : n > 0 := by omega
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h3 : n - 3 > 0 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h0 h0) h1) h2) h3

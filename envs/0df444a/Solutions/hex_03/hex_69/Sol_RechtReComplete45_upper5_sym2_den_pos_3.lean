-- Prove2me | solution 3 for RechtReComplete45.upper5_sym2_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:32:38.130724+00:00
-- url     : https://prove2.me/submissions/123dc158-a338-4b31-ae19-ecd5c41b1d02

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 5) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) > 0 := by
  have h0 : n > 0 := by omega
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h3 : n - 3 > 0 := by omega
  have h4 : n - 4 > 0 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h0 h1) h2) h3) h4

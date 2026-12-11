-- Prove2me | solution 1 for RechtReComplete45.sharp4_sym2_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:03:18.33803+00:00
-- url     : https://prove2.me/submissions/cdfe6352-6f23-4285-ab15-394b616c519c

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) (hn : n ≥ 4) :
    n * n * (n - 1) * (n - 2) * (n - 3) > 0 := by
  repeat apply Int.mul_pos
  all_goals omega

-- Prove2me | solution 2 for RechtReComplete45.upper5_sym2_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:03:30.338945+00:00
-- url     : https://prove2.me/submissions/665b046e-c55b-45e2-8202-50f0d182c486

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) (hn : n ≥ 5) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) > 0 := by
  repeat apply Int.mul_pos
  all_goals omega

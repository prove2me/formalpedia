-- Prove2me | solution 2 for SkewKasteleynCore.kast_strip3_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:10:14.34701+00:00
-- url     : https://prove2.me/submissions/a8fcad63-538f-43f8-b838-044213bd07d5

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (6 * m - 2) + 2 = 6 * m := by
  omega

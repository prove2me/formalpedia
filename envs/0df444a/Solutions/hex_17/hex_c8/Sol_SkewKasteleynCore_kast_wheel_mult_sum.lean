-- Prove2me | solution 1 for SkewKasteleynCore.kast_wheel_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:11:15.942031+00:00
-- url     : https://prove2.me/submissions/db894111-bf95-4ef1-97c7-5eb928bccfa9

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (m : Nat) (hm : 2 ≤ m) :
    (2 * m - 2) + 2 = 2 * m := by
  omega

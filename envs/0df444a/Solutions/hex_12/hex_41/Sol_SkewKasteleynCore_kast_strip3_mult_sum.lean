-- Prove2me | solution 1 for SkewKasteleynCore.kast_strip3_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:10:03.492093+00:00
-- url     : https://prove2.me/submissions/96ab263b-9054-4ab0-8d06-2fb52e31776c

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (6 * m - 2) + 2 = 6 * m := by omega

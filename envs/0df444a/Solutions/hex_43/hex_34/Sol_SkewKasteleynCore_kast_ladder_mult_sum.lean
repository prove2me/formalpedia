-- Prove2me | solution 1 for SkewKasteleynCore.kast_ladder_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:10:02.788043+00:00
-- url     : https://prove2.me/submissions/cca41cbb-22d3-44b2-8bb1-ad9a52724a95

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    (2 * n - 2) + 2 = 2 * n := by
  omega

-- Prove2me | solution 1 for CutRankHarsanyiExt.open_problems_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:01:49.030341+00:00
-- url     : https://prove2.me/submissions/e6fb2d3f-4a9a-4d1f-bd3c-4825cab14d91

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    (3 ^ 8 * 12 ^ 4 = 4 ^ 4 * 3 ^ 12) ∧
    (4 ^ 3 * 8 = 4 ^ 4 * 2) ∧
    (3617 > 7 * 510) ∧
    (43867 > 54 * 798) ∧
    (174611 > 529 * 330) ∧
    (3617 * 629 ^ 16 > 510 * 2 * 20922789888000 * 100 ^ 16) ∧
    (174611 * 629 ^ 20 > 330 * 2 * 2432902008176640000 * 100 ^ 20) := by
  decide

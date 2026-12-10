-- Prove2me | solution 1 for F140GrassmannPolarSNF.w3_q43_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:40:55.667156+00:00
-- url     : https://prove2.me/submissions/049e074e-286b-4954-8791-b9d915c6da03

import Mathlib.Tactic

theorem solution :
    (3 + 1) * (3 * 3 + 1) = 40 ∧
    (3 * (3 - 1) * (3 - 1) : Int) / 2 = 6 ∧
    (3 * 3 + 1) * (3 + 1) * (3 + 1) = 160 := by
  norm_num

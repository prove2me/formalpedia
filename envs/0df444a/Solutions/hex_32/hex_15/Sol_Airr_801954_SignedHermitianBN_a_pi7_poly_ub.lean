-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.a_pi7_poly_ub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:04:07.611849+00:00
-- url     : https://prove2.me/submissions/78a90f9f-7f5c-4f53-a33b-3017f6d81d01

import Mathlib.Tactic.NormNum

theorem solution :
    0 < (18020 : Int) ^ 3 - 18020 ^ 2 * 10000 - 2 * 18020 * 10000 ^ 2 + 10000 ^ 3 := by
  norm_num

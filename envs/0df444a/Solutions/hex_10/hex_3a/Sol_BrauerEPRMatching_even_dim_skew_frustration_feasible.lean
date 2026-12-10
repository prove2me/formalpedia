-- Prove2me | solution 1 for BrauerEPRMatching.even_dim_skew_frustration_feasible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:40.598357+00:00
-- url     : https://prove2.me/submissions/5e07aa30-c882-48e9-a827-373d9275b000

import Mathlib
set_option autoImplicit false

theorem solution (k : Int) :
    2 * 0 + 2 * k + 0 = 2 * k := by
  ring

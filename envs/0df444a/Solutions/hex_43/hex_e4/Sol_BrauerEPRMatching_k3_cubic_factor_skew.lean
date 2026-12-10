-- Prove2me | solution 1 for BrauerEPRMatching.k3_cubic_factor_skew
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:52:56.453973+00:00
-- url     : https://prove2.me/submissions/3c7e2758-95dc-4fd8-8a89-07edbaba8ef4

import Mathlib
set_option autoImplicit false

theorem solution (x : Int) :
    x * x * x - 3 * x + 2 = (x + 2) * ((x - 1) * (x - 1)) := by
  ring

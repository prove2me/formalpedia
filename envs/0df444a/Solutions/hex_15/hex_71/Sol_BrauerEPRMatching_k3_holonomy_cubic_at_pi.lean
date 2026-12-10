-- Prove2me | solution 1 for BrauerEPRMatching.k3_holonomy_cubic_at_pi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:14.322019+00:00
-- url     : https://prove2.me/submissions/629cd9a8-fde4-41c3-a1cd-f198bd2783e4

import Mathlib
set_option autoImplicit false

theorem solution :
    (1 : Int) * 1 * 1 - 3 * 1 - 2 * (-1) = 0 := by
  norm_num

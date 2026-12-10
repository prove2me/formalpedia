-- Prove2me | solution 1 for BrauerEPRMatching.k3_holonomy_cubic_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:23.39499+00:00
-- url     : https://prove2.me/submissions/135be477-a055-4fda-b893-a89b28dcf6a4

import Mathlib
set_option autoImplicit false

theorem solution :
    (2 : Int) * 2 * 2 - 3 * 2 - 2 * 1 = 0 := by
  norm_num

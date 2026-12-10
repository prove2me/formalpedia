-- Prove2me | solution 1 for BrauerEPRMatching.star_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:54:07.734743+00:00
-- url     : https://prove2.me/submissions/e0cd5c51-9060-425a-9592-76cd769c5acf

import Mathlib
set_option autoImplicit false

theorem solution (k d : Int) :
    1 * (d + (k - 1) + (1 - 1)) = k + (d - 1) * 1 := by
  ring

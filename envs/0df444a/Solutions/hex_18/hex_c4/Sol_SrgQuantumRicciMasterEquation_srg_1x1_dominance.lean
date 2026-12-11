-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:55:05.797553+00:00
-- url     : https://prove2.me/submissions/d9095742-cbed-4094-95f9-4d2079169dc9

import Mathlib

set_option autoImplicit false

theorem solution (v k lam : Int) (hv : v ≥ 5) (hk : k ≥ 2) :
    (lam * v + 4) < (2 * k + lam) * v := by nlinarith

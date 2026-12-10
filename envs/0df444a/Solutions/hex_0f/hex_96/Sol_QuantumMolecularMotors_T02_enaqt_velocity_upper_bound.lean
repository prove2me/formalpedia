-- Prove2me | solution 1 for QuantumMolecularMotors.T02_enaqt_velocity_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:13:11.843746+00:00
-- url     : https://prove2.me/submissions/e2b3ca1c-9073-4649-9e43-10f8bcc4a328

import Mathlib

theorem solution (A d y : Int) (_hA : 0 < A) (_hd : 0 < d) :
    A * (2 * d + y) ≤ A * A + A * y + d * d := by
  nlinarith [sq_nonneg (A-d)]

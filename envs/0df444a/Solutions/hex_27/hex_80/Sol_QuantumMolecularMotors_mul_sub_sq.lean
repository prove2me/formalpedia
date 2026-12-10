-- Prove2me | solution 1 for QuantumMolecularMotors.mul_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:11:08.293807+00:00
-- url     : https://prove2.me/submissions/e4b45bb3-ab3c-47be-9696-83bdf40c1e2d

import Mathlib

theorem solution (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
  ring

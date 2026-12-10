-- Prove2me | solution 1 for QuantumMolecularMotors.mul_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:11:07.239749+00:00
-- url     : https://prove2.me/submissions/b29863f6-0d1a-4f28-948c-df4e83509c8e

import Mathlib

theorem solution (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  ring

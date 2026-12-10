-- Prove2me | solution 1 for QuantumMolecularMotors.T16_drive_amgm_exact_deficit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:14:51.815758+00:00
-- url     : https://prove2.me/submissions/b05bc148-dbd3-4f40-b6e7-34cbb69a71c6

import Mathlib

theorem solution (A d y : Int) :
    (A * A + A * y + d * d) * (A * A + A * y + d * d) - 4 * (A * y) * (A * A + d * d)
      = ((A * A + d * d) - A * y) * ((A * A + d * d) - A * y) := by
  ring

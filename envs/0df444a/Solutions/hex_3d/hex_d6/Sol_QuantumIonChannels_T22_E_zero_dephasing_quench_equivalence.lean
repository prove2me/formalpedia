-- Prove2me | solution 1 for QuantumIonChannels.T22_E_zero_dephasing_quench_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:18:51.581074+00:00
-- url     : https://prove2.me/submissions/e001ecbe-a717-41d9-9ad6-b62d78858943

import Mathlib

theorem solution (A y Ln Ld : Int) :
    (Ld * y > 16 * Ln * (A + y)) ↔ (16 * Ln * A < (Ld - 16 * Ln) * y) := by
  constructor <;> intro h <;> nlinarith

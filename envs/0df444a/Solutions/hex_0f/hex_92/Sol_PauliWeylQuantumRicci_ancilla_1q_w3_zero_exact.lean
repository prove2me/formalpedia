-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_w3_zero_exact
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:39:20.358945+00:00
-- url     : https://prove2.me/submissions/7217f030-6ffa-45ad-8528-a86b5bf7b366

import Mathlib.Tactic.Ring

theorem solution (w2 : Int) :
    2 * w2 = 2 * (w2 + 0) := by
  ring

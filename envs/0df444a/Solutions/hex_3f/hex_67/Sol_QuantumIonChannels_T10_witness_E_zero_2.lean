-- Prove2me | solution 2 for QuantumIonChannels.T10_witness_E_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:17:04.187017+00:00
-- url     : https://prove2.me/submissions/91d8de92-8d69-41b8-b011-a92e623e0f03

import Mathlib

theorem solution (W2 : Int) :
    16 * (3 * W2 - W2) = 2 * (4 * W2) * 4 := by
  ring

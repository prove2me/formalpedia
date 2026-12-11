-- Prove2me | solution 1 for QuantumGeneRegulation.T10_resonant_optimal_drive_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:07.307894+00:00
-- url     : https://prove2.me/submissions/125c5154-5580-4246-827d-fadec025c2d5

import Mathlib.Tactic

theorem solution (y u : Int) :
    (y + 1) * (y + u * u) - y * ((1 + u) * (1 + u)) = (y - u) * (y - u) := by
  ring

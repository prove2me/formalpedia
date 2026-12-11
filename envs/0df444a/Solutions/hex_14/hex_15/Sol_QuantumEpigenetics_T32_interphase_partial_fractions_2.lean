-- Prove2me | solution 2 for QuantumEpigenetics.T32_interphase_partial_fractions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:04:05.47647+00:00
-- url     : https://prove2.me/submissions/57bf4adc-da7d-4685-8eb9-29a69d3381fa

import Mathlib.Tactic

theorem solution (d p : Int) : (1 - d) * ((1 - p) * (d * p - 1)) + p * (d * p - 1) + d * d * (p * (1 - p)) = d - 1 := by ring

-- Prove2me | solution 1 for QuantumGeneRegulation.T26_golden_ratio_peak_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:06:05.364713+00:00
-- url     : https://prove2.me/submissions/8613a02e-daa9-49fc-af8b-c86f7a7413cb

import Mathlib.Tactic

theorem solution :
    ((1236 * 1236 + 2 * 1236 * 1000 - 4 * 1000000 : Int) < 0) ∧
     ((1237 * 1237 + 2 * 1237 * 1000 - 4 * 1000000 : Int) > 0) := by norm_num

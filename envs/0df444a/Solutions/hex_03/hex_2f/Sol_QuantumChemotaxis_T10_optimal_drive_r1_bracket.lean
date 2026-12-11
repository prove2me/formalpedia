-- Prove2me | solution 1 for QuantumChemotaxis.T10_optimal_drive_r1_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:55:16.49637+00:00
-- url     : https://prove2.me/submissions/9ebe725e-2cf7-42f9-ba64-ed7d8105049a

import Mathlib

theorem solution :
    ((605 * 605 + 6 * 605 * 1000 - 4 * 1000 * 1000 : Int) < 0) ∧
    ((606 * 606 + 6 * 606 * 1000 - 4 * 1000 * 1000 : Int) > 0) := by norm_num

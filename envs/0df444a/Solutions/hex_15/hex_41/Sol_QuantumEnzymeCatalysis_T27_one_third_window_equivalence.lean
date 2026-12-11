-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T27_one_third_window_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:59:50.873401+00:00
-- url     : https://prove2.me/submissions/7f1c541d-2f68-4d4a-91eb-e2ccf05711fa

import Mathlib

theorem solution (A d : Int) :
    2 * (A * A - d * d) - A * (A * A + d * d) =
    A * A * (2 - A) - d * d * (2 + A) := by ring

-- Prove2me | solution 1 for QuantumGeneRegulation.T28_reentrant_d35_A1_classical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:07:20.061715+00:00
-- url     : https://prove2.me/submissions/b0a5b79d-e18c-44ac-82b1-5b77578a000e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    (103 * 4 > 3 * 136) ∧ (103 * 4 = 412) ∧ (3 * 136 = 408) := by
  norm_num

-- Prove2me | solution 1 for QuantumGeneRegulation.T15_finite_g3_quantum_beats_classical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:01:20.668777+00:00
-- url     : https://prove2.me/submissions/a4661667-3e9b-4765-a023-50f40ad73c75

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : (71 * 9 < 8 * 80) ∧ (2 * 5 * 32 - 36 = 284) ∧ (284 = 4 * 71) ∧ (320 = 4 * 80) := by norm_num

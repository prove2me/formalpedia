-- Prove2me | solution 1 for QuantumGeneRegulation.T29_reentrant_d35_A54_breaks_34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:07:41.527835+00:00
-- url     : https://prove2.me/submissions/eb6917c2-a518-4cf1-8319-a5d045f24920

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    (75 * 25 > 9 * 208) ∧ (23067 * 4 < 3 * 30760) ∧ (23067 * 4 = 92268) ∧ (3 * 30760 = 92280) := by
  norm_num

-- Prove2me | solution 1 for QuantumGeneRegulation.T35_transcriptional_enaqt_boost_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:08:03.306774+00:00
-- url     : https://prove2.me/submissions/0afb9246-f3b2-4a1e-b450-e0199aa57ae2

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    (2 * (1 + 1 + 4) = 12) ∧ (2 * (4 + 2 + 4) = 20) ∧ (2 * 12 > 1 * 20) := by
  norm_num

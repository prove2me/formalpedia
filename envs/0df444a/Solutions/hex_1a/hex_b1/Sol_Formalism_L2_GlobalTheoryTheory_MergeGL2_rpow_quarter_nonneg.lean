-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.rpow_quarter_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T11:29:49.170768+00:00
-- url     : https://prove2.me/submissions/4de82159-ccc1-47c9-828d-9bdc83620240

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

theorem solution (Q : ℝ) : 0 ≤ Q ^ (1 / 4 : ℝ) := by
  rcases le_or_gt 0 Q with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h, show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring,
        Real.cos_pi_div_four]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

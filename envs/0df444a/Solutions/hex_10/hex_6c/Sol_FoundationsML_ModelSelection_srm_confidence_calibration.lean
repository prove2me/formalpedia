-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_confidence_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:15:28.678056+00:00
-- url     : https://prove2.me/submissions/28f95104-5d05-4a2f-a43e-e883289f4cc1

import Mathlib

theorem solution (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    3 * Real.exp (-((m : ℝ) * Real.sqrt (2 * Real.log (3 / δ) / m) ^ 2 / 2)) = δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (3 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  rw [Real.sq_sqrt (by positivity)]
  have : (m : ℝ) * (2 * Real.log (3 / δ) / m) / 2 = Real.log (3 / δ) := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

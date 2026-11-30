-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_vs_srm_explicit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:22:23.465104+00:00
-- url     : https://prove2.me/submissions/8fa8844b-adce-4658-9d7a-3c721e5ac058

import Mathlib

theorem solution (RCV RSRM α δ : ℝ) (m kCV kSRM : ℕ) (hα : 0 < α) (hm : 0 < m)
    (hkCV : 1 ≤ kCV) (hkCVm : kCV ≤ m + 1) (hkSRMm : kSRM ≤ m + 1)
    (hbound : RCV - RSRM ≤
      2 * Real.sqrt (Real.log (max kCV kSRM : ℕ) / (α * m)) +
        2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m))) :
    RCV - RSRM ≤
      2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m)) +
        2 * Real.sqrt (Real.log ((m : ℝ) + 1) / (α * m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmax1 : (1 : ℝ) ≤ ((max kCV kSRM : ℕ) : ℝ) := by
    exact_mod_cast le_trans hkCV (le_max_left _ _)
  have hmaxm : ((max kCV kSRM : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast max_le hkCVm hkSRMm
  have hlog : Real.log ((max kCV kSRM : ℕ) : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by linarith) hmaxm
  have hsq : Real.sqrt (Real.log ((max kCV kSRM : ℕ) : ℝ) / (α * m)) ≤
      Real.sqrt (Real.log ((m : ℝ) + 1) / (α * m)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog (by positivity))
  linarith

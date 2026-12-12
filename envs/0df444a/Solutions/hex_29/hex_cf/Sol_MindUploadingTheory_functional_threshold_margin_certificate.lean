-- Prove2me | solution 1 for MindUploadingTheory.functional_threshold_margin_certificate
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:32:57.471724+00:00
-- url     : https://prove2.me/submissions/dbb28b5b-2470-454b-b3d9-ef15ad00cd78

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem solution (a b threshold error : ℝ)
    (he : 0 ≤ error) (herr : |a-b| ≤ error)
    (hmargin : error < |a-threshold|) :
    (threshold < a ↔ threshold < b) ∧ (a < threshold ↔ b < threshold) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  rcases le_total a threshold with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hmargin
    have ha : a < threshold := by linarith
    have hb : b < threshold := by linarith
    simp [ha, hb, ha.not_gt, hb.not_gt]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hmargin
    have ha : threshold < a := by linarith
    have hb : threshold < b := by linarith
    simp [ha, hb, ha.not_gt, hb.not_gt]

-- Prove2me | solution 1 for FoundationsML.ModelSelection.sign_classifier_zero_one_loss_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:19.246286+00:00
-- url     : https://prove2.me/submissions/9517ef1a-d754-4744-8470-c003406824d7

import Mathlib

theorem solution (u y : ℝ) (hy : y = 1 ∨ y = -1) :
    (if (if 0 ≤ u then (1 : ℝ) else -1) ≠ y then (1 : ℝ) else 0) =
        (if y * u < 0 then (1 : ℝ) else 0) + (if u = 0 ∧ y = -1 then (1 : ℝ) else 0) ∧
      (if (if 0 ≤ u then (1 : ℝ) else -1) ≠ y then (1 : ℝ) else 0) ≤
        (if y * u ≤ 0 then (1 : ℝ) else 0) := by
  rcases hy with rfl | rfl
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · simp [not_le.mpr hu, hu, hu.le]; norm_num
    · subst hu; norm_num
    · simp [hu.le, not_lt.mpr hu.le, hu.ne']; split_ifs <;> norm_num
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · simp [not_le.mpr hu, hu.ne, not_lt.mpr (by linarith : (0:ℝ) ≤ -u)]
    · subst hu; norm_num
    · simp [hu.le, hu.ne', (by linarith : -u < 0), (by linarith : -u ≤ 0)]
      norm_num

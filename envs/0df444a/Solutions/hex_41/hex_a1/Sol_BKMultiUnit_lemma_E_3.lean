-- Prove2me | solution 1 for BKMultiUnit.lemma_E_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:46:58.205342+00:00
-- url     : https://prove2.me/submissions/1e2d9d9a-a0ab-4cef-8c39-608eb9fc6b98

import Theorems.hex_19.hex_5c.Thm_BKMultiUnit_uniform_large_truncExp_bound

open BKMultiUnit MeasureTheory Set
open scoped ENNReal

theorem solution (n : ℕ) (hn : 594 ≤ n) (r : ℝ) (hr : r ∈ Icc (5/4:ℝ) 2) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by
  apply uniform_large_truncExp_bound n (by omega)
  exact ⟨by linarith [hr.1],hr.2.trans Real.exp_one_gt_two.le⟩

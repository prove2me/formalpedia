-- Prove2me | Definitions.hex_e5.hex_f8.Def_SourceProof_00154b873eaf92daa4392825
-- name    : SourceProof_00154b873eaf92daa4392825
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T00:30:36.730725+00:00
-- url     : https://prove2.me/theorems/e5f8d1d2-25d4-4884-9705-cf27d2d88630
-- title:
--   StochLean source theorem: StochLean.norm_quadraticPairSum_sub_selected_le
-- statement:
--   If the endpoint-pair weight is bounded in absolute value by $C\ge0$ on cells containing none of a finite set of selected times, the absolute difference between the full weighted quadratic sum and its selected-cell contribution is bounded by $C$ times the unweighted quadratic variation sum.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/QuadraticPairTailBounds.lean#L29-L50

import Definitions.hex_23.hex_5a.Def_StochLean_Analysis_PathVariation_Basic_F005
import Definitions.hex_97.hex_48.Def_StochLean_Analysis_PathVariation_QuadraticPairSums_F000
import Definitions.hex_30.hex_a1.Def_SourceProof_7c6d8d18037d7238bba1bdb8

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Quadratic-pair estimates after removing finitely selected cells -/

@[expose] public section

open Set Finset
open scoped NNReal

namespace StochLean

theorem _root_.Prove2MeSourceProof.h_00154b873eaf92daa4392825 {T : ℝ≥0} (π : TimePartition T)
    (A : Finset ℝ≥0) (Φ : ℝ → ℝ → ℝ) (x : ℝ≥0 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i : Fin π.size, (∀ s ∈ A, s ∉ Ioc (π.left i) (π.right i)) →
      ‖Φ (x (π.left i)) (x (π.right i))‖ ≤ C) :
    ‖quadraticPairSum π Φ x T -
      ∑ i : Fin π.size, if ∃ s ∈ A, s ∈ Ioc (π.left i) (π.right i)
        then Φ (x (π.left i)) (x (π.right i)) * (π.increment x i) ^ 2 else 0‖ ≤
      C * quadraticVariationSum π x := by
  classical
  rw [_root_.Prove2MeSourceProof.h_7c6d8d18037d7238bba1bdb8, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin π.size, C * (π.increment x i) ^ 2 := by
      apply sum_le_sum
      intro i _
      by_cases he : ∃ s ∈ A, s ∈ Ioc (π.left i) (π.right i)
      · simp only [if_pos he, sub_self, norm_zero]
        exact mul_nonneg hC (sq_nonneg _)
      · simp only [if_neg he, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right
          (hbound i (fun s hs hsc ↦ he ⟨s, hs, hsc⟩)) (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; rfl
end StochLean



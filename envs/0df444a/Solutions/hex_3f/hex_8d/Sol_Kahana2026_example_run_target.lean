-- Prove2me | solution 1 for Kahana2026.example_run_target
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:02:31.651635+00:00
-- url     : https://prove2.me/submissions/97582adf-cba2-459a-a4ad-f238ad75a559

import Mathlib
import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
set_option autoImplicit false
set_option autoImplicit false
open Finset Kahana2026

namespace Kahana2026

theorem example_run_target_arch :
    pre (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) 5 / 2 = 7 ∧
    rrsOf 2 5 (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) = 4 ∧
    targetOf 2 5 (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) 7 = 21 / 4 := by
  refine ⟨by norm_num [pre, Finset.sum_range_succ], by norm_num [rrsOf, Finset.sum_range_succ], ?_⟩
  unfold targetOf
  rw [if_neg (by norm_num), dif_pos (by norm_num)]
  have hR : rrsOf 2 5 (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) = 4 := by
    norm_num [rrsOf, Finset.sum_range_succ]
  rw [hR]
  have hmin : (Finset.Icc 2 5).inf' ⟨2, by simp⟩
      (ratio (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) 7) = 21 / 4 := by
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (show 5 ∈ Finset.Icc 2 5 by simp)) ?_
      norm_num [ratio, pre, Finset.sum_range_succ]
    · apply Finset.le_inf'
      intro h hh
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
      interval_cases h <;> norm_num [ratio, pre, Finset.sum_range_succ]
  rw [hmin]; norm_num

end Kahana2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Kahana2026 in
theorem solution :
    pre (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) 5 / 2 = 7 ∧
    rrsOf 2 5 (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) = 4 ∧
    targetOf 2 5 (fun j => ([6, 2, 2, 2, 2] : List ℝ).getD j 0) 7 = 21 / 4 := by
  apply Kahana2026.example_run_target_arch <;> assumption

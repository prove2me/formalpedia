-- Prove2me | solution 1 for Noba2021.Bridges.clippedGapSaturation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:46:24.974126+00:00
-- url     : https://prove2.me/submissions/3594815f-efc7-4b41-b498-4d8440371c12

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (m d : ℝ) (hd : 0 ≤ d) :
    let E := max 0 m - max 0 (m-d);
    E ∈ Icc 0 d ∧ (m ≤ 0 → E = 0) ∧ (d ≤ m → E = d) ∧
      Monotone (fun u : ℝ => max 0 u-max 0 (u-d)) := by
  dsimp only
  have H (u : ℝ) : max 0 u-max 0 (u-d) = min (max 0 u) d := by
    rcases le_or_gt u 0 with hu | hu
    · rw [max_eq_left hu,max_eq_left (by linarith),sub_zero,min_eq_left hd]
    · rcases le_or_gt u d with hur | hur
      · rw [max_eq_right hu.le,max_eq_left (sub_nonpos.mpr hur),sub_zero,min_eq_left hur]
      · rw [max_eq_right hu.le,max_eq_right (sub_nonneg.mpr hur.le),min_eq_right hur.le]
        ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [H]
    exact ⟨le_min (le_max_left _ _) hd,min_le_right _ _⟩
  · intro hm
    rw [H,max_eq_left hm,min_eq_left hd]
  · intro hm
    rw [H,max_eq_right (hd.trans hm),min_eq_right hm]
  · intro x y hxy
    dsimp only
    rw [H,H]
    exact min_le_min (max_le_max le_rfl hxy) le_rfl

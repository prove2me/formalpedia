-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_clipped_grid_masked_difference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:28:19.364885+00:00
-- url     : https://prove2.me/submissions/3230acbd-3974-4213-82f4-50955df9fbb3

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (F : ℝ≥0 → ℝ≥0 → ℝ) (hdiag : ∀ t, F t t = 0)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : ℝ≥0) (N : ℕ) :
    (∑ i ∈ Finset.range N, F (min (u i) θ) (min (u (i+1)) θ)) -
      (∑ i ∈ Finset.range N, if u i < θ then F (u i) (u (i+1)) else 0) =
      ∑ i ∈ Finset.range N, if u i < θ ∧ θ < u (i+1) then
        F (u i) θ - F (u i) (u (i+1)) else 0 := by 
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hl : u i < θ
  · by_cases hr : u (i+1) ≤ θ
    · simp [hl,min_eq_left hl.le,min_eq_left hr,not_lt_of_ge hr]
    · have hr' : θ < u (i+1) := lt_of_not_ge hr
      simp [hl,hr',min_eq_left hl.le,min_eq_right hr'.le]
  · have hl' : θ ≤ u i := le_of_not_gt hl
    have hr : θ ≤ u (i+1) := hl'.trans (hu (Nat.le_succ i))
    simp [hl,min_eq_right hl',min_eq_right hr,hdiag]

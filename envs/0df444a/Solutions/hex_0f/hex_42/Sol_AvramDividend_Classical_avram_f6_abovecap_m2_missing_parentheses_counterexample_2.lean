-- Prove2me | solution 2 for AvramDividend.Classical.avram_f6_abovecap_m2_missing_parentheses_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:46.191457+00:00
-- url     : https://prove2.me/submissions/6006dc2e-ca08-4cd9-aadc-c63fc0926f95

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
theorem solution :
    let w : ℝ → ℝ := fun y =>
      if y < 0 then 0 else if y ≤ 1 then y else 2 - y
    let V : ℝ → ℝ := fun y =>
      if y ≤ 1 then w y else w 1 + (y - 1)
    (∑ _i ∈ Finset.range (2 : ℕ),
      V (1 + 1 / (2 : ℝ)) - w (1 + 1 / (2 : ℝ))) ≠ (2 : ℝ) := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop

-- Prove2me | solution 2 for AvramDividend.Classical.avram_gaussianB_original_fixedj9_caplinear_exact_upper_band_and_cap_defect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:40.50809+00:00
-- url     : https://prove2.me/submissions/f4a3121d-3de7-478e-978d-d6fa9a8227bb

import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.NormNum
open scoped ENNReal
noncomputable section
theorem solution :
    let C : ℝ≥0∞ := ENNReal.ofReal (1 / 8 : ℝ)
    let j : ℕ := 9
    let b : ℝ := C.toReal *
      (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
    let w : ℝ → ℝ := fun y =>
      if y < 0 then 0 else 2 * y - 4 * y ^ 2
    b = (5 / 44 : ℝ) ∧
      ((w C.toReal - w b) - (C.toReal - b)) =
        (1 / 1936 : ℝ) := by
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

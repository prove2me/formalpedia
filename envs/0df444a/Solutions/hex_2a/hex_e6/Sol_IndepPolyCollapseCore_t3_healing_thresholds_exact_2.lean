-- Prove2me | solution 2 for IndepPolyCollapseCore.t3_healing_thresholds_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.570548+00:00
-- url     : https://prove2.me/submissions/8a5aa893-7a27-4bf0-8a5b-f491e08e8e02

import Mathlib
import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore
theorem solution :
    isLogConcave (polyBlowupCoclique (polyTkm 3 4) 2) = true ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 5) 2) = true ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 6) 2) = false ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 6) 3) = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop

-- Prove2me | solution 2 for GeneralizedQuadrangleSNFCore.t02_gq_large_vertex_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.230954+00:00
-- url     : https://prove2.me/submissions/641a2d1a-ac63-43c7-92de-7c481f1170cc

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore
theorem solution :
    gqOrder 3 5 = 64 ∧ gqDeg 3 5 = 18 ∧
    gqOrder 4 4 = 85 ∧ gqDeg 4 4 = 20 ∧
    gqOrder 5 3 = 96 ∧ gqDeg 5 3 = 20 ∧
    gqOrder 3 9 = 112 ∧ gqDeg 3 9 = 30 ∧
    gqOrder 5 5 = 156 ∧ gqDeg 5 5 = 30 := by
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

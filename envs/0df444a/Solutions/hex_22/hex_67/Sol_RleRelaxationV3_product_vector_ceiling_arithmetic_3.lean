-- Prove2me | solution 3 for RleRelaxationV3.product_vector_ceiling_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:25.43777+00:00
-- url     : https://prove2.me/submissions/aa6655dc-780f-4cad-a7c1-07a50f025ef5

import Mathlib
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3
theorem solution :
    let projNormSq : Q := qMul ⟨1, 2, by decide⟩ ⟨1, 3, by decide⟩
    let basisTrace : Q := qMul (qOfInt 6) projNormSq
    let avgRayleigh : Q := qMul basisTrace ⟨1, 3, by decide⟩
    qEq projNormSq ⟨1, 6, by decide⟩ ∧
    qEq basisTrace qOne ∧
    qEq avgRayleigh ⟨1, 3, by decide⟩ ∧
    qEq (qSub qOne avgRayleigh) ⟨2, 3, by decide⟩ := by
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

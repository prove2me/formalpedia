-- Prove2me | solution 2 for RleRelaxationV3.torus_optimum_attainment
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.008747+00:00
-- url     : https://prove2.me/submissions/c525a1de-482a-44bd-8d40-3e2312b1b10d

import Mathlib
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3
theorem solution :
    let u0 : Q := ⟨7, 10, by decide⟩
    let v0 : Q := ⟨-2, 5, by decide⟩
    qEq (rleA u0 v0) ⟨3, 25, by decide⟩ ∧
    qEq (rleB u0 v0) ⟨4, 25, by decide⟩ ∧
    qEq (rleC1 u0 v0) ⟨9, 50, by decide⟩ ∧
    qEq (rleC0 u0 v0) ⟨9, 50, by decide⟩ ∧
    qEq (s0Poly u0) ⟨-1, 25, by decide⟩ ∧
    qEq (s2dPoly v0) ⟨-1, 25, by decide⟩ ∧
    qEq (k2dPoly u0 v0) ⟨-2, 25, by decide⟩ ∧
    qEq (h2dBound u0 v0) ⟨2, 25, by decide⟩ := by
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

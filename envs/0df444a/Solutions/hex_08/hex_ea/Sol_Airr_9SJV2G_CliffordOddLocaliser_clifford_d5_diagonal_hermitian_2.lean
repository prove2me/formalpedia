-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:59.132499+00:00
-- url     : https://prove2.me/submissions/2d850d96-c534-41d2-abc2-a0d2d0cc37a4

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt
theorem solution :
    (∀ r c : Fin 16, cliffordD5L0 r c = ⟨d5L0Int r c, 0⟩) ∧
    (∀ r c : Fin 16, cliffordD5Gd r c = ⟨d5GdInt r c, 0⟩) ∧
    (∀ r c : Fin 16, d5L0Int c r = d5L0Int r c) := by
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

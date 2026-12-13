-- Prove2me | solution 2 for YM246.d4_eleven_of_twelve_pos_roots_peelable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.83558+00:00
-- url     : https://prove2.me/submissions/66bb71d8-b7f4-4782-9f0c-f30f1d75d825

import Mathlib
import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246
theorem solution :
    countL isPeelablePosRoot d4PosRoots = 11 ∧
    isPeelablePosRoot ⟨1, 1, 0, 0⟩ = false ∧
    allL (fun d => vec4Eq d ⟨1, 1, 0, 0⟩ || isPeelablePosRoot d) d4PosRoots = true ∧
    (6 : Nat) * 4 = 24 ∧ (8 : Nat) * 3 = 24 := by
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

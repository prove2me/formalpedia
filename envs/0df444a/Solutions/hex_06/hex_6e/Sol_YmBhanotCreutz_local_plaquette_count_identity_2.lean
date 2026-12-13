-- Prove2me | solution 2 for YmBhanotCreutz.local_plaquette_count_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:38:35.675117+00:00
-- url     : https://prove2.me/submissions/dbafd420-f1db-4727-9f9a-0ea6a9b5d070

import Mathlib
import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz
theorem solution (m : Nat) :
    1 + 4 * (2 * m + 1) = 8 * m + 5 := by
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

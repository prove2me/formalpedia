-- Prove2me | solution 2 for MitoTwoBandCubicHopfieldCert.cert_c08_cd2_deuteration_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.606951+00:00
-- url     : https://prove2.me/submissions/88f3eb4a-39eb-4ad9-a043-f1adb248ebdb

import Mathlib
import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert
theorem solution :
    Q3_factored (583 * 583) 865 627 658 78 99 < 0 /\
    0 < Q3_factored (584 * 584) 865 627 658 78 99 /\
    0 < Q3_factored (642 * 642) 865 627 658 78 99 /\
    Q3_factored (643 * 643) 865 627 658 78 99 < 0 /\
    Q3_factored (951 * 951) 865 627 658 78 99 < 0 /\
    0 < Q3_factored (952 * 952) 865 627 658 78 99 /\
    658 < 750 /\ 584 + 100 < 710 := by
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

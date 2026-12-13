-- Prove2me | solution 2 for Ym148So3DsWeylTail.thm41b_harmonic_parity_doubling_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:13.778187+00:00
-- url     : https://prove2.me/submissions/af79da3a-0735-4d0b-924d-cefcd635e0be

import Mathlib
import Definitions.hex_75.hex_6c.Def_So3DsWeylTailCerts_9649S2

open Ym148So3DsWeylTail
theorem solution : thm41bCheck = true := by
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

-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_q4_noncomm_u2_raw_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.554491+00:00
-- url     : https://prove2.me/submissions/fc90452e-6f28-480f-85d8-7f1ec356186c

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS
theorem solution :
    mat4FrobSq (mat4Sub (mat4Add (mat4Add rotB0 rotB1) (mat4Add rotB2 rotB3)) (mat4Id 50)) = 0 ∧
    mat4Tr rotB0 = 50 ∧ mat4Tr rotB1 = 50 ∧ mat4Tr rotB2 = 50 ∧ mat4Tr rotB3 = 50 ∧
    mat4FrobSq (mat4Comm rotB0 rotB2) = 180000 ∧
    mat4D4 rotB0 rotB1 rotB2 rotB3 = 781250 ∧
    (mat4FrobSq (rotH rotB0) + mat4FrobSq (rotH rotB1) +
     mat4FrobSq (rotH rotB2) + mat4FrobSq (rotH rotB3)) = 10000 := by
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

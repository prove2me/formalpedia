-- Prove2me | solution 3 for ProportionalBipartite.thm12_step5b_double_shift_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.300317+00:00
-- url     : https://prove2.me/submissions/91930b5d-6c42-45ee-b188-6cf80f479403

import Mathlib
import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams
theorem solution (k u_size a1 u1 u2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hu1 : u1 + a1 ≤ k) (hu2 : u2 + 1 ≤ k)
    (hU : u1 + u2 ≤ u_size)
    (hB1 : u_size + 2 * (k - a1 - u1) ≤ 2 * k - 4)
    (hB2 : u_size + 2 * (k - 1 - u2) ≤ 2 * k - 4) : False := by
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

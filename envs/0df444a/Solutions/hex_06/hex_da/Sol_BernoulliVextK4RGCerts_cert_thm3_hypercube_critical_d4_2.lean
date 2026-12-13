-- Prove2me | solution 2 for BernoulliVextK4RGCerts.cert_thm3_hypercube_critical_d4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.286297+00:00
-- url     : https://prove2.me/submissions/143ae437-3770-46e2-b516-a076f53b156c

import Mathlib
import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts
theorem solution :
    -- d=2: (d-1)*(E-(V-1)) = 1*(4-3) = 1 < 2*F = 2 (diff -1)
    -- d=3: 2*(12-7) = 10 < 2*6 = 12 (diff -2)
    -- d=4: 3*(32-15) = 51 = 2*24 + 3 (Delta(4) = 3)
    -- d=5: 4*(80-31) = 196 = 2*80 + 36 (Delta(5) = 36)
    -- d=6: 5*(192-63) = 645 = 2*240 + 165 (Delta(6) = 165)
    (1 * (4 - 3) + 1 == 2 * 1)
    && (2 * (12 - 7) + 2 == 2 * 6)
    && (3 * (32 - 15) == 2 * 24 + 3)
    && (4 * (80 - 31) == 2 * 80 + 36)
    && (5 * (192 - 63) == 2 * 240 + 165)
    && checkAllNat 6 (fun i =>
      let d := i + 4
      let V := pow2 d
      let E := d * pow2 (d - 1)
      let F2 := d * (d - 1) * pow2 (d - 2) -- 2 * F
      let lhs := (d - 1) * (E + 1 - V)
      let rhs := F2 + (d - 1) * ((d - 4) * pow2 (d - 2) + 1)
      lhs == rhs && lhs > F2) = true := by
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

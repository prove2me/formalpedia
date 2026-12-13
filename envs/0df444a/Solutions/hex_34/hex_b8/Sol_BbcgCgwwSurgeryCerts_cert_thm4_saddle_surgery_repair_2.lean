-- Prove2me | solution 2 for BbcgCgwwSurgeryCerts.cert_thm4_saddle_surgery_repair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.093885+00:00
-- url     : https://prove2.me/submissions/f9605f10-ce2e-4c30-b9fe-2510501e228d

import Mathlib
theorem solution :
    -- Exact surgery Laplacian Delta_HS s_+(U_{2, N-2}) = (N-2)*(N*(N-2) - 1)/N:
    -- (1) SU(5): 3*(5*3 - 1)/5 = 42/5
    ((5 - 2) * (5 * (5 - 2) - 1) = 42) ∧
    -- (2) SU(6): 4*(6*4 - 1)/6 = 92/6 = 46/3
    ((6 - 2) * (6 * (6 - 2) - 1) = 92) ∧ (92 * 3 = 46 * 6) ∧
    -- (3) SU(6) post-surgery at lambda = 1/25 < h_+ = 1/20:
    --     7/18 - (1/25)*(46/3) = (175 - 276)/450 = -101/450 < 0
    (Nat.blt 20 25 = true) ∧
    (7 * 25 = 175) ∧ (46 * 6 = 276) ∧ (276 - 175 = 101) ∧ (18 * 25 = 450) ∧
    -- (4) SU(5) post-surgery at lambda = 1/20 < h_+ = 1/15: 0 - (1/20)*(42/5) = -21/50 < 0
    (Nat.blt 15 20 = true) ∧ (42 * 50 = 21 * 100) := by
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

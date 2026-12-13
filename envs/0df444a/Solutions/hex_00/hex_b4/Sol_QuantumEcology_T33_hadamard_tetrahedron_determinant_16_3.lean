-- Prove2me | solution 3 for QuantumEcology.T33_hadamard_tetrahedron_determinant_16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.597203+00:00
-- url     : https://prove2.me/submissions/073a02fd-2d07-4182-ad3c-087abd04fb72

import Mathlib
theorem solution :
    -- Compute det(W_tet) by cofactor expansion along row 1:
    let c0 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * ((-1) * 1 - (-1) * (-1)) + (-1) * ((-1) * (-1) - 1 * (-1))
    let c1 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - 1 * 1)
    let c2 := (1 : Int) * ((-1) * 1 - (-1) * (-1)) - 1 * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let c3 := (1 : Int) * ((-1) * (-1) - 1 * (-1)) - 1 * (1 * (-1) - 1 * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let detW := 1 * c0 - 1 * c1 + 1 * c2 - 1 * c3
    detW = -16 ∧ detW * detW = 256 := by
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

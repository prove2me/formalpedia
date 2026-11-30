-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_17_kernels
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:36:16.706369+00:00
-- url     : https://prove2.me/submissions/687cbaf7-bb84-4133-91f5-1511b43c399c

import Mathlib

set_option autoImplicit false

theorem solution
    (s : ℂ) (hs : s ≠ 0) :
    !![1, 0; 0, -1] * !![1, 1; 1, -1] = !![1, 1; 1, -1] * !![0, 1; 1, 0] ∧
    (∀ a b c d : ℂ,
      ((1 / 2 : ℂ) • !![1, 1; 1, -1]) *
          (!![0, 1; 1, 0] * (!![1, 1; 1, -1] * !![a, b; c, d] * ((1 / 2 : ℂ) • !![1, 1; 1, -1])).transpose *
            !![0, 1; 1, 0]) * !![1, 1; 1, -1] =
        !![1, 0; 0, -1] * (!![a, b; c, d]).transpose * !![1, 0; 0, -1]) ∧
    !![1, 0; 0, -1] * (!![1, 0; 0, s]).transpose * !![1, 0; 0, -1] = !![1, 0; 0, s] ∧
    !![1, 0; 0, -1] * (!![0, 1; 1, 0] * !![1, 0; 0, s]).transpose * !![1, 0; 0, -1] =
      (-s) • (!![0, 1; 1, 0] * !![1, 0; 0, s⁻¹]) ∧
    !![1, 0; 0, -s] * !![0, 1; 1, 0] = !![0, 1; -s, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b c d
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.vecMul, dotProduct] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hs]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

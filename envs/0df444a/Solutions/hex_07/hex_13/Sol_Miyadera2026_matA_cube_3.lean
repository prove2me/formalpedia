-- Prove2me | solution 3 for Miyadera2026.matA_cube
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:53:18.077702+00:00
-- url     : https://prove2.me/submissions/61377c1c-72c4-434d-bccf-6ae69fafa316

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

set_option autoImplicit false

open Finset Matrix Miyadera2026

theorem solution :
    matA ^ 2 = !![0, 1; -1, -1] ∧ matA ^ 3 = 1 ∧
      matA.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hs : matA ^ 2 = !![0, 1; -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, matA]
  refine ⟨hs, ?_, ?_⟩
  · rw [pow_succ, hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, matA]
  · rw [Matrix.charpoly_fin_two]
    have ht : matA.trace = -1 := by
      norm_num [Matrix.trace, Fin.sum_univ_two, matA]
    have hd : matA.det = 1 := by
      norm_num [Matrix.det_fin_two, matA]
    simp [ht, hd, sub_eq_add_neg]

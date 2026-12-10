-- Prove2me | solution 1 for Golovanov2026ParallelSum.example_rank_two
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:12:36.169709+00:00
-- url     : https://prove2.me/submissions/8ddb92bf-a31e-4d8a-a621-3f73d4067de3

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution :
    let N : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let C : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
    let X : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    IsRegularNilpotent N ∧ IsRegularNilpotent C ∧ (N + C).det = 1 ∧
      (N + C)⁻¹ = !![0, 1, 0, -1; 1, 0, -1, 0; 0, 0, 0, 1; 0, 0, 1, 0] ∧ parallelSum N C = E 0 3 + E 1 2 ∧
      ∀ e : ℂ, (N + e • X) * (N + C)⁻¹ * (C - e • X) = !![0, e, 0, 1; -e, 0, 1, 0; 0, e^2 - e, 0, e; e^2 + e, 0, -e, 0] ∧
        (N + e • X).det = -e ∧ (C - e • X).det = e := by
  intro N C X
  have hinv : (N + C)⁻¹ = !![0, 1, 0, -1; 1, 0, -1, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hinv, ?_, fun e => ⟨?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · show N ^ 3 ≠ 0
    intro h; have := congrFun (congrFun h 0) 3
    simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · show C ^ 3 ≠ 0
    intro h; have := congrFun (congrFun h 1) 2
    simp [C, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · have hS : N + C = !![0, 1, 0, 1; 1, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, C]
    rw [hS, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  · rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, E, Matrix.single, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, X, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · have hS : N + e • X = !![0, 1, 0, 0; 0, 0, 1, 0; 0, e, 0, 1; e, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, X]
    rw [hS, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  · have hS : C - e • X = !![0, 0, 0, 1; 1, 0, 0, 0; 0, -e, 0, 0; -e, 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, X]
    rw [hS, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
    ring



-- Prove2me | solution 1 for Golovanov2026ParallelSum.critical_point_example
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:08:43.178993+00:00
-- url     : https://prove2.me/submissions/c135e12d-f322-425a-aff6-30ba3afbc847

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution (s : ℂ) :
    let a : Matrix (Fin 2) (Fin 2) ℂ := !![2, s; 0, -1]
    a - a * 1 * a = (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ a - (1 - a) = !![3, 2 * s; 0, -3] ∧
      (a - (1 - a)).det = -9 ∧
      (1 - (2 : ℂ) • (1 * a) - (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
      (1 - (2 : ℂ) • (1 * a) + (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [Matrix.det_fin_two]; ring
  · simp [Matrix.det_fin_two] <;> norm_num
  · simp [Matrix.det_fin_two] <;> norm_num



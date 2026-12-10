-- Prove2me | solution 1 for Golovanov2026ParallelSum.normal_form_computations
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:11:06.387284+00:00
-- url     : https://prove2.me/submissions/ccff6bd7-4bc2-4213-bdd8-10e79e3f4c2a

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {F : Type*} [Field F] (u v w : F) (h : u * v * (1 + u) ≠ 0) :
    let N : Matrix (Fin 3) (Fin 3) F := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let C : Matrix (Fin 3) (Fin 3) F := !![0, u, 0; 0, 0, 0; v, w, 0]
    let β : Matrix (Fin 3) (Fin 3) F :=
      !![-w / (v * (1 + u)), 0, 1 / v; 1 / (1 + u), 0, 0; 0, 1, 0]
    N ^ 3 = 0 ∧ C ^ 3 = 0 ∧ (N + C).det = v * (1 + u) ∧ (N + C)⁻¹ = β ∧
      parallelSum N C = (u / (1 + u)) • E 0 1 ∧ adjugate N = E 0 2 ∧
      adjugate C = (u * v) • E 2 1 ∧ 3 - 2 * (N * β).trace = (u - 1) / (u + 1) ∧
      β.trace = -w / (v * (1 + u)) ∧ β.det = 1 / (v * (1 + u)) := by
  intro N C β
  have hu : u ≠ 0 := by intro h0; apply h; simp [h0]
  have hv : v ≠ 0 := by intro h0; apply h; simp [h0]
  have h1 : 1 + u ≠ 0 := by intro h0; apply h; simp [h0]
  have h1' : u + 1 ≠ 0 := by rwa [add_comm]
  have hinv : (N + C)⁻¹ = β := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, β, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_, hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_three]; simp [N, C]; ring
  · rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, β, E, Matrix.single, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring
  · rw [Matrix.adjugate_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, E, Matrix.single]
  · rw [Matrix.adjugate_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, E, Matrix.single]
  · simp [Matrix.trace_fin_three, N, β, Matrix.mul_apply, Fin.sum_univ_succ]; field_simp; ring
  · simp [Matrix.trace_fin_three, β]
  · rw [Matrix.det_fin_three]; simp [β]; field_simp



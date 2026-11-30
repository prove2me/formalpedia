-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_2_7_kernels_bell
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:09:01.599969+00:00
-- url     : https://prove2.me/submissions/1a43b466-a1b7-4f40-8259-5dedf8774971

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix

theorem solution :
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ, ∀ a b : Fin 2,
      (!![(0 : ℂ), 1; 1, 0] * B * !![(0 : ℂ), 1; 1, 0]) a b = B (Fin.rev a) (Fin.rev b)) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ, ∀ a b : Fin 2,
      (!![(0 : ℂ), 1; 1, 0] * Bᵀ * !![(0 : ℂ), 1; 1, 0]) a b = B (Fin.rev b) (Fin.rev a)) ∧
    (∀ U V : Matrix (Fin 2) (Fin 2) ℂ, ∑ x : Fin 2 × Fin 2, U x.1 x.2 * V x.1 x.2 = (Uᵀ * V).trace) ∧
    (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; 1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, 1] ∧
     !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, -1] ∧
     !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; -1, 0] ∧
     (!![(0 : ℂ), 1; -1, 0])ᵀ = -!![(0 : ℂ), 1; -1, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.rev, Matrix.vecMul, dotProduct]
  · intro B a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.rev, Matrix.vecMul, dotProduct]
  · intro U V
    simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

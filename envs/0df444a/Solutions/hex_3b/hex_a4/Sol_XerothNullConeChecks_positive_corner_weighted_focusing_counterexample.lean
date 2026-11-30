-- Prove2me | solution 1 for XerothNullConeChecks.positive_corner_weighted_focusing_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T01:18:23.689297+00:00
-- url     : https://prove2.me/submissions/545e76dd-763c-4dbb-8139-9485f1bf7abf

import Mathlib

open Matrix
open scoped BigOperators

theorem solution :
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1/10, -(3/10); -(3/10), 9/10]
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![9/10, -(3/10); -(3/10), 1/10]
    let ψ : Fin 2 → ℝ := ![1,1]
    P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧
    D₁ * D₁ + D₂ * D₂ = (10 : ℝ) • 1 ∧
    (∀ u : Fin 2 → ℝ,
      (2/5 : ℝ) * dotProduct u u ≤ dotProduct u ((P₁ + P₂).mulVec u)) ∧
    (∀ t : ℝ, (D₁ * (1 + t • P₁) * D₁ + D₂ * (1 + t • P₂) * D₂).mulVec ψ
      = (10 : ℝ) • ψ) := by
  dsimp only
  have finiteSum (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, finiteSum]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, finiteSum]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, finiteSum, Matrix.one_apply]
  · intro u
    simp [dotProduct, Matrix.mulVec, finiteSum]
    nlinarith [sq_nonneg (u 0 - u 1)]
  · intro t
    ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, finiteSum, Matrix.one_apply] <;> norm_num <;> ring

-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_3_edge_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:25.401361+00:00
-- url     : https://prove2.me/submissions/d4dfb3ca-122b-41ea-9910-2e146ea1f3cb

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem solution :
    (∀ (D X : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), D.transpose * X * D = lam • X →
      ∀ u v : Fin 2 → ℂ,
        (D.mulVec u) ⬝ᵥ (X.mulVec (D.mulVec v)) = lam * (u ⬝ᵥ (X.mulVec v))) ∧
    (∀ (D X : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), D.transpose * X * D = lam • X →
      ∀ (E : ℕ) (u v : Fin E → Fin 2 → ℂ),
        ∏ e, ((D.mulVec (u e)) ⬝ᵥ (X.mulVec (D.mulVec (v e)))) =
          lam ^ E * ∏ e, ((u e) ⬝ᵥ (X.mulVec (v e)))) ∧
    (∀ a b : ℂ, (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![a, 0; 0, b] =
        (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ a b : ℂ, (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![0, a; b, 0] =
        (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have edge : ∀ (D X : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), D.transpose * X * D = lam • X →
      ∀ u v : Fin 2 → ℂ,
        (D.mulVec u) ⬝ᵥ (X.mulVec (D.mulVec v)) = lam * (u ⬝ᵥ (X.mulVec v)) := by
    intro D X lam h u v
    have : (D.mulVec u) ⬝ᵥ (X.mulVec (D.mulVec v)) = u ⬝ᵥ ((D.transpose * X * D).mulVec v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.dotProduct_mulVec]
    rw [this, h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨edge, ?_, ?_, ?_⟩
  · intro D X lam h E u v
    rw [Finset.prod_congr rfl (fun e _ => edge D X lam h (u e) (v e)), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

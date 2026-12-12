-- Prove2me | solution 1 for FiniteFunctionMatrix.trace_transition_pow_eq_card_fixedPoints
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:24:55.664815+00:00
-- url     : https://prove2.me/submissions/17f61a15-0281-439c-ba0c-ddad7a59a5fd

import Mathlib

namespace FiniteFunctionMatrix

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- The row transition matrix of a self-map. Each row has its one at the image of its index. -/
private def transition (f : ι → ι) : Matrix ι ι R :=
  fun i j => if f i = j then 1 else 0

/-- The product of two row transition matrices represents first applying the left map. -/
private theorem transition_mul (f g : ι → ι) :
    (transition f : Matrix ι ι R) * transition g = transition (g ∘ f) := by
  ext i j
  simp only [Matrix.mul_apply, transition, Function.comp_apply]
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Matrix powers represent iterates of a finite self-map. -/
private theorem transition_pow (f : ι → ι) (m : ℕ) :
    (transition f : Matrix ι ι R) ^ m = transition f^[m] := by
  induction m with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [transition, h]
  | succ m ih =>
    rw [pow_succ, ih, transition_mul]
    congr 1
    ext i
    exact (Function.iterate_succ_apply' f m i).symm

/-- The trace of the (m)-th power counts the fixed points of the (m)-th iterate. -/
private theorem trace_transition_pow_eq_card_fixedPoints (f : ι → ι) (m : ℕ) :
    let P : Matrix ι ι R := fun i j => if f i = j then 1 else 0
    Matrix.trace (P ^ m) = ((Finset.univ.filter (fun i => f^[m] i = i)).card : R) := by
  change Matrix.trace ((transition f : Matrix ι ι R) ^ m) = _
  rw [transition_pow]
  simp [Matrix.trace, Matrix.diag, transition]

end FiniteFunctionMatrix

theorem solution {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (f : ι → ι) (m : ℕ) :
    let P : Matrix ι ι R := fun i j => if f i = j then 1 else 0
    Matrix.trace (P ^ m) = ((Finset.univ.filter (fun i => f^[m] i = i)).card : R) := by
  exact FiniteFunctionMatrix.trace_transition_pow_eq_card_fixedPoints f m

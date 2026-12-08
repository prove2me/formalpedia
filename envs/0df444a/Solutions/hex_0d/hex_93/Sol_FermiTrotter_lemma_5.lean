-- Prove2me | solution 1 for FermiTrotter.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:48.730044+00:00
-- url     : https://prove2.me/submissions/5693886a-b13f-4ef0-aa37-c48655fb248d

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Matrix

theorem solution (k : ℕ) (w : Matrix (Fin k) (Fin k) ℝ) (hsymm : wᵀ = w)
    (hnonneg : ∀ i j, 0 ≤ w i j) (v : Fin k → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, w i j * v i * v j ≤ ⨆ i, ∑ j, w i j := by
  have hsym (i j : Fin k) : w i j = w j i := by
    exact congrFun (congrFun hsymm j) i
  have hterm (i j : Fin k) :
      w i j * v i * v j ≤ (w i j * v i ^ 2 + w i j * v j ^ 2) / 2 := by
    nlinarith [mul_nonneg (hnonneg i j) (sq_nonneg (v i - v j))]
  have hswap : (∑ i, ∑ j, w i j * v j ^ 2) = ∑ i, ∑ j, w i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hquad : (∑ i, ∑ j, w i j * v i * v j) ≤ ∑ i, ∑ j, w i j * v i ^ 2 := by
    have havg : (∑ i, ∑ j, w i j * v i * v j) ≤
        ((∑ i, ∑ j, w i j * v i ^ 2) + (∑ i, ∑ j, w i j * v j ^ 2)) / 2 := by
      calc
        _ ≤ ∑ i, ∑ j, (w i j * v i ^ 2 + w i j * v j ^ 2) / 2 := by
          exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i j
        _ = _ := by
          simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hswap] at havg
    linarith
  calc
    _ ≤ ∑ i, ∑ j, w i j * v i ^ 2 := hquad
    _ = ∑ i, (v i ^ 2) * ∑ j, w i j := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ ∑ i, (v i ^ 2) * (⨆ i, ∑ j, w i j) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range (fun i : Fin k => ∑ j, w i j)) i)
        (sq_nonneg (v i))
    _ = _ := by rw [← Finset.sum_mul, hv, one_mul]

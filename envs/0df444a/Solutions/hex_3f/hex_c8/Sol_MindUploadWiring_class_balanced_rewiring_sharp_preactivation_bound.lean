-- Prove2me | solution 1 for MindUploadWiring.class_balanced_rewiring_sharp_preactivation_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:06:43.92515+00:00
-- url     : https://prove2.me/submissions/6b191020-e4c1-46d9-9e0c-811fec1e258d

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
theorem solution
    (k : Nat) (n : Fin k → Nat)
    (w : (i : Fin k) → Fin (n i) → ℝ) (m r : Fin k → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hbal : ∀ i, ∑ j, w i j = 0) :
    let effect : ((i : Fin k) → Fin (n i) → ℝ) → ℝ :=
      fun x => ∑ i, ∑ j, w i j * x i j
    let bound : ℝ := ∑ i, r i * (∑ j, |w i j|)
    (∀ x, (∀ i j, |x i j - m i| ≤ r i) → |effect x| ≤ bound) ∧
      ∃ x, (∀ i j, |x i j - m i| ≤ r i) ∧ effect x = bound := by
  intro effect bound
  constructor
  · intro x hx
    have hrw : effect x = ∑ i, ∑ j, w i j * (x i j - m i) := by
      simp only [effect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hbal, zero_mul, sub_zero]
    rw [hrw]
    simp only [bound]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm (r i)]
    exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)
  · refine ⟨fun i j => m i + (if 0 ≤ w i j then r i else -r i), ?_, ?_⟩
    · intro i j
      dsimp only
      split_ifs <;> simp [abs_of_nonneg (hr i)]
    · simp only [effect, bound]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : ∀ j, w i j * (m i + if 0 ≤ w i j then r i else -r i) = w i j * m i + r i * |w i j| := by
        intro j
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, ← Finset.sum_mul, hbal i,
        zero_mul, zero_add, Finset.mul_sum]

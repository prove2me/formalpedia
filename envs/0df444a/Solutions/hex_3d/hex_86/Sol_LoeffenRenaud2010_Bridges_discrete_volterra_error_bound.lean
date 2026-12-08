-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discrete_volterra_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:19:40.273476+00:00
-- url     : https://prove2.me/submissions/e9f9cb0d-e028-4162-b033-19c9b908d1e6

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
set_option autoImplicit false

theorem solution (e : ℕ → ℝ) (δ c : ℝ) (hc : 0 ≤ c)
    (he : ∀ n : ℕ, e n ≤ δ + c * ∑ i ∈ Finset.range n, e i) :
    ∀ n : ℕ, e n ≤ δ * (1 + c) ^ n := by
  let s (n : ℕ) := δ + c * ∑ i ∈ Finset.range n, e i
  have hs : ∀ n, s n ≤ δ * (1 + c) ^ n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have he₁ : c * e n ≤ c * s n := mul_le_mul_of_nonneg_left (he n) hc
      calc
        s (n + 1) = s n + c * e n := by simp [s, Finset.sum_range_succ, mul_add, add_assoc]
        _ ≤ s n + c * s n := add_le_add_right he₁ (s n)
        _ = (1 + c) * s n := by ring
        _ ≤ (1 + c) * (δ * (1 + c) ^ n) :=
          mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one hc)
        _ = δ * (1 + c) ^ (n + 1) := by rw [pow_succ]; ring
  exact fun n => (he n).trans (hs n)

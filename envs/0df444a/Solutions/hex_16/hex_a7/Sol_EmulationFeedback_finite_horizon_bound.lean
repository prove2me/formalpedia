-- Prove2me | solution 1 for EmulationFeedback.finite_horizon_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:41:12.301635+00:00
-- url     : https://prove2.me/submissions/8fd1660f-786e-4f05-a881-b8fd8849c056

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution (a b c δ η : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (x u : Nat → ℝ) (hx : ∀ t, 0 ≤ x t) (hu : ∀ t, 0 ≤ u t)
    (hinput : ∀ t, u t ≤ c * x t + η)
    (hstep : ∀ t, x (t+1) ≤ a * x t + b * u t + δ) :
    ∀ t : Nat, x t ≤ (a + b * c)^t * x 0 +
      (δ + b * η) * ∑ k ∈ Finset.range t, (a + b * c)^k := by
  -- The closed loop gain `a + b * c` is nonnegative.
  have hr : 0 ≤ a + b * c := add_nonneg ha (mul_nonneg hb hc)
  -- Substituting the input bound gives a one-step affine bound.
  have hone : ∀ t, x (t+1) ≤ (a + b * c) * x t + (δ + b * η) := by
    intro t
    have h1 := hstep t
    have h2 : b * u t ≤ b * (c * x t + η) := mul_le_mul_of_nonneg_left (hinput t) hb
    linarith
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    -- Geometric sum recursion: `∑_{k<t+1} r^k = r * ∑_{k<t} r^k + 1`.
    have hsum : ∑ k ∈ Finset.range (t+1), (a + b * c)^k
        = (a + b * c) * ∑ k ∈ Finset.range t, (a + b * c)^k + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ', pow_zero]
    rw [hsum]
    calc x (t+1) ≤ (a + b * c) * x t + (δ + b * η) := hone t
      _ ≤ (a + b * c) * ((a + b * c)^t * x 0
            + (δ + b * η) * ∑ k ∈ Finset.range t, (a + b * c)^k) + (δ + b * η) := by
          have := mul_le_mul_of_nonneg_left ih hr
          linarith
      _ = (a + b * c)^(t+1) * x 0
            + (δ + b * η) * ((a + b * c) * ∑ k ∈ Finset.range t, (a + b * c)^k + 1) := by
          ring

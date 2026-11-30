-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitGridThresholdV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:36:52.440928+00:00
-- url     : https://prove2.me/submissions/afe3a477-c728-437a-a901-775193dda1fc

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- First supermultiplicative grid threshold crossing. -/
theorem solution
    (h : ℝ → ℝ) (a r : ℝ) (ha : 0 < a)
    (hstart : a ≤ h r)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, 0 < j → j < k → a ≤ h ((j : ℝ) * r)) ∧
      a ^ 2 ≤ h ((k : ℝ) * r) ∧ h ((k : ℝ) * r) < a := by
  classical
  let k := Nat.find hdecay
  have hk := Nat.find_spec hdecay
  change 0 < k ∧ h ((k : ℝ) * r) < a at hk
  have hmin (j : ℕ) (hj : 0 < j) (hjk : j < k) :
      a ≤ h ((j : ℝ) * r) := by
    by_contra hn
    exact (Nat.find_min hdecay hjk) ⟨hj, lt_of_not_ge hn⟩
  have hk2 : 2 ≤ k := by
    by_contra hn
    have he : k = 1 := by omega
    exact (not_lt_of_ge hstart) (by simpa [he] using hk.2)
  have hp := hmin (k - 1) (by omega) (by omega)
  have he : ((k - 1 : ℕ) : ℝ) * r + r = (k : ℝ) * r := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  refine ⟨k, hk2, hmin, ?_, hk.2⟩
  calc
    a ^ 2 = a * a := by ring
    _ ≤ h (((k - 1 : ℕ) : ℝ) * r) * h r :=
      mul_le_mul hp hstart ha.le (ha.le.trans hp)
    _ ≤ h (((k - 1 : ℕ) : ℝ) * r + r) := hmul _ _
    _ = h ((k : ℝ) * r) := congrArg h he


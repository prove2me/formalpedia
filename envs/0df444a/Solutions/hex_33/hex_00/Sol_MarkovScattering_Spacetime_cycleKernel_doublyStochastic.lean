-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleKernel_doublyStochastic
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:05:34.52245+00:00
-- url     : https://prove2.me/submissions/ce497875-d37a-43ad-b1ba-db316c7ad628

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

private theorem cycleEnergy_pos (η : ℝ) : 0 < cycleEnergy η :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)
private theorem cycleWeight_row_sum (n : ℕ) [NeZero n] (η : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y = cycleEnergy η := by
  classical
  simp [cycleWeight, cycleEnergy, Finset.sum_add_distrib]
private theorem cycleWeight_reverse (n : ℕ) (η : ℝ) (x y : ZMod n) :
    cycleWeight n (-η) x y = cycleWeight n η y x := by
  have hplus : (x = y + 1) = (y = x - 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  have hminus : (x = y - 1) = (y = x + 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [cycleWeight, neg_neg, hplus, hminus, add_comm]

theorem solution (n : ℕ) [NeZero n] (η : ℝ) :
    (∀ x y, 0 ≤ cycleKernel n η x y) ∧
    (∀ x, ∑ y : ZMod n, cycleKernel n η x y = 1) ∧
    (∀ y, ∑ x : ZMod n, cycleKernel n η x y = 1) := by
  have hrow (s : ℝ) (x : ZMod n) : ∑ y : ZMod n, cycleKernel n s x y = 1 := by
    rw [← div_self (cycleEnergy_pos s).ne']
    simp only [cycleKernel, div_eq_mul_inv, ← Finset.sum_mul, cycleWeight_row_sum]
  refine ⟨?_, hrow η, ?_⟩
  · intro x y
    apply div_nonneg ?_ (cycleEnergy_pos η).le
    unfold cycleWeight
    exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  · intro y
    have henergy : cycleEnergy (-η) = cycleEnergy η := by
      simp [cycleEnergy, add_comm]
    simpa only [cycleKernel, cycleWeight_reverse, henergy] using hrow (-η) y

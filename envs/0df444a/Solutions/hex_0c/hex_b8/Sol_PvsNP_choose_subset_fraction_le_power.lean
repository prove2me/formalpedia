-- Prove2me | solution 1 for PvsNP.choose_subset_fraction_le_power
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:27:39.817374+00:00
-- url     : https://prove2.me/submissions/f766771b-599d-49fc-8fca-6693975f6728

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

theorem solution (good total draws : ℕ) (sizes : good ≤ total) :
    good.choose draws * total ^ draws ≤ total.choose draws * good ^ draws := by
  have factor (k : ℕ) : (good - k) * total ≤ (total - k) * good := by
    by_cases within : k ≤ good
    · have first : (good - k) * total + k * total = good * total := by
        rw [← Nat.add_mul, Nat.sub_add_cancel within]
      have second : (total - k) * good + k * good = good * total := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (within.trans sizes), Nat.mul_comm]
      have order := Nat.mul_le_mul_left k sizes
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : good ≤ k), Nat.zero_mul]
      exact Nat.zero_le _
  have comparison (k : ℕ) : good.descFactorial k * total ^ k ≤ total.descFactorial k * good ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.descFactorial_succ, Nat.pow_succ]
      calc
        _ = ((good - k) * total) * (good.descFactorial k * total ^ k) := by ac_rfl
        _ ≤ ((total - k) * good) * (total.descFactorial k * good ^ k) :=
          Nat.mul_le_mul (factor k) ih
        _ = _ := by ac_rfl
  have scaled := comparison draws
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] at scaled
  exact Nat.le_of_mul_le_mul_left scaled (Nat.factorial_pos draws)

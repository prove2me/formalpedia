-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_choose_div_succ
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.878409+00:00
-- url     : https://prove2.me/submissions/78c25f96-2401-4e7d-81fd-460783b331ba

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) / (k + 1) = (2 ^ (n + 1) - 1) / (n + 1) := by
  have h : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) / (k + 1) = ((n + 1).choose (k + 1) : ℚ) / (n + 1) := by
    intro k _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have := Nat.add_one_mul_choose_eq n k
    have hq : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) = ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast at hq
    linarith
  rw [Finset.sum_congr rfl h, ← Finset.sum_div]
  congr 1
  have h2 := Nat.sum_range_choose (n + 1)
  rw [Finset.sum_range_succ'] at h2
  have h3 : (∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ)) + 1 = 2 ^ (n + 1) := by
    exact_mod_cast (by simpa using h2)
  linarith

-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_choose_mul_choose_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:34:07.028125+00:00
-- url     : https://prove2.me/submissions/53a1255f-86eb-48f3-8c5a-235f2b4c7452

import Mathlib

set_option autoImplicit false
theorem solution (m n r : ℕ) :
    ∑ k ∈ Finset.range (m + 1), m.choose k * n.choose (k + r) = (m + n).choose (m + r) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change _ = ∑ k ∈ Finset.range (m+r+1), m.choose k * n.choose (m+r-k)
  rw [show m+r+1 = (m+1)+r by omega, Finset.sum_range_add (fun k => m.choose k * n.choose (m+r-k)) (m+1) r]
  have hz : (∑ i ∈ Finset.range r, m.choose (m+1+i) * n.choose (m+r-(m+1+i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (show m < m+1+i by omega), zero_mul]
  rw [hz, add_zero, ← Finset.sum_flip (n := m) (fun i => m.choose i * n.choose (i+r))]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range_succ_iff.mp hi
  rw [Nat.choose_symm h, show m-i+r = m+r-i by omega]

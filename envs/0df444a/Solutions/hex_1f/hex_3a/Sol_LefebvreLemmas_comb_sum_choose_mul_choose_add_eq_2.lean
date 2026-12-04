-- Prove2me | solution 2 for LefebvreLemmas.comb_sum_choose_mul_choose_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:12.355742+00:00
-- url     : https://prove2.me/submissions/0e7ef707-6c23-41a9-b150-315e9152cd17

import Mathlib

set_option autoImplicit false

theorem solution (m n r : ℕ) :
    ∑ k ∈ Finset.range (m + 1), m.choose k * n.choose (k + r) = (m + n).choose (m + r) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j),
    show (m + r).succ = (m + 1) + r by omega]
  -- the terms with i > m vanish
  have hz : ∑ x ∈ Finset.range r, m.choose (m + 1 + x) * n.choose (m + r - (m + 1 + x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hsplit : ∑ k ∈ Finset.range (m + 1 + r), m.choose k * n.choose (m + r - k)
      = ∑ k ∈ Finset.range (m + 1), m.choose k * n.choose (m + r - k)
        + ∑ x ∈ Finset.range r, m.choose (m + 1 + x) * n.choose (m + r - (m + 1 + x)) :=
    Finset.sum_range_add _ _ _
  rw [hsplit, hz, add_zero, ← Finset.sum_range_reflect (fun i => m.choose i * n.choose (m + r - i)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  rw [Nat.choose_symm_of_eq_add (show m = (m + 1 - 1 - k) + k by omega),
    show m + r - (m + 1 - 1 - k) = k + r by omega]

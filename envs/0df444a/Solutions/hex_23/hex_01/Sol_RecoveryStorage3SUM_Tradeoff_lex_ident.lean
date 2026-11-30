-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.lex_ident
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:51:45.749735+00:00
-- url     : https://prove2.me/submissions/df0ceb00-e061-4b9c-bcee-e0ada7e50c27

import Mathlib
set_option autoImplicit false
theorem solution (m k : ℕ) (hk : 0 < k) :
    Set.BijOn (fun x : ℕ => (x / k, x % k)) (↑(Finset.range (m * k)) : Set ℕ)
      (↑(Finset.range m ×ˢ Finset.range k) : Set (ℕ × ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_range, Set.mem_Iio] at hx
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨(Nat.div_lt_iff_lt_mul hk).mpr hx, Nat.mod_lt x hk⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.div_add_mod x k, ← Nat.div_add_mod y k, hxy.1, hxy.2]
  · rintro ⟨i, j⟩ hij
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hij
    refine ⟨i * k + j, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      nlinarith [hij.1, hij.2]
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hij.2, Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hij.2]

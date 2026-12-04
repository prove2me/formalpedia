-- Prove2me | solution 1 for LefebvreLemmas.alg_conj_pow_order
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:29.703401+00:00
-- url     : https://prove2.me/submissions/1946162c-ef43-4c8a-934b-67117b690fb2

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (a b : G) (k m : ℕ) (hk : 1 ≤ k)
    (ha : a ^ m = 1) (hab : a * b * a⁻¹ = b ^ k) : b ^ (k ^ m - 1) = 1 := by
  have key : ∀ j : ℕ, a ^ j * b * (a ^ j)⁻¹ = b ^ (k ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc a ^ (j + 1) * b * (a ^ (j + 1))⁻¹ = a * (a ^ j * b * (a ^ j)⁻¹) * a⁻¹ := by
            rw [pow_succ']; group
        _ = a * b ^ (k ^ j) * a⁻¹ := by rw [ih]
        _ = (a * b * a⁻¹) ^ (k ^ j) := by rw [conj_pow]
        _ = (b ^ k) ^ (k ^ j) := by rw [hab]
        _ = b ^ (k ^ (j + 1)) := by rw [← pow_mul, pow_succ, mul_comm]
  have hm := key m
  rw [ha, one_mul, inv_one, mul_one] at hm
  have hpos : 1 ≤ k ^ m := Nat.one_le_pow _ _ hk
  have h3 : b ^ (k ^ m - 1) * b = 1 * b := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]
    exact hm.symm
  exact mul_right_cancel h3

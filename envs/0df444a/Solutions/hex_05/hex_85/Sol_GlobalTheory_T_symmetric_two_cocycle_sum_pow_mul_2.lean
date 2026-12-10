-- Prove2me | solution 2 for GlobalTheory.T.symmetric_two_cocycle_sum_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:24:09.255739+00:00
-- url     : https://prove2.me/submissions/7b798396-8416-4db6-9aa4-a0e6807b5e10

import Mathlib
set_option autoImplicit false
theorem solution : ∀ (Γ D : Type) [CommGroup Γ] [AddCommGroup D] (c : Γ → Γ → D), (∀ x y, c x y = c y x) → (∀ x y z, c y z - c (x * y) z + c x (y * z) - c x y = 0) → ∀ (n : ℕ) (x y : Γ), ∑ i ∈ Finset.range n, c ((x * y) ^ i) (x * y) + n • c x y = ∑ i ∈ Finset.range n, c (x ^ i) x + ∑ i ∈ Finset.range n, c (y ^ i) y + c (x ^ n) (y ^ n) - c 1 1 := by
  intro Γ D _ _ c hs hc n x y
  have key : ∀ a b x y : Γ, c (a * b) (x * y) + c x y = c a x + c b y + c (a * x) (b * y) - c a b := by
    intro a b x y
    have e1 := hc a b (x * y)
    have e2 := hc b x y
    have e3 := hc a x (b * y)
    have e4 := hc x b y
    have m1 : x * b = b * x := mul_comm _ _
    have m4 : b * (x * y) = x * (b * y) := by
      rw [← mul_assoc b, mul_comm b x, mul_assoc]
    rw [m1] at e4
    rw [m4] at e1
    have h6 := sub_eq_zero.mpr (hs x b)
    have h := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) e3 e1) e2) e4) h6
    rw [← sub_eq_zero]
    convert h using 1
    · abel
    · simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, succ_nsmul]
    have := key (x ^ n) (y ^ n) x y
    rw [← mul_pow, ← pow_succ, ← pow_succ] at this
    have h1 := sub_eq_zero.mpr ih
    have h2 := sub_eq_zero.mpr this
    rw [← sub_eq_zero]
    convert congrArg₂ (· + ·) h1 h2 using 1
    · abel
    · simp

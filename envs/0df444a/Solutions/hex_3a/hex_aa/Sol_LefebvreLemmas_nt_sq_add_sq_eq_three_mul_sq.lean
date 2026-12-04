-- Prove2me | solution 1 for LefebvreLemmas.nt_sq_add_sq_eq_three_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:21:22.926491+00:00
-- url     : https://prove2.me/submissions/f88faabc-86e0-40e1-9834-122e22e5b4fb

import Mathlib

set_option autoImplicit false

private lemma three_dvd_of_sq_add_sq (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero] at h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h <;> omega

theorem solution (x y z : ℤ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices key : ∀ N : ℕ, ∀ x y z : ℤ, z.natAbs = N → x ^ 2 + y ^ 2 = 3 * z ^ 2 → z = 0 by
    have hz := key _ x y z rfl h
    subst hz
    have : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by assumption), by simp_all, rfl⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hN h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_of_sq_add_sq x y ⟨z ^ 2, h⟩
    have hz3 : 3 ∣ z := by
      have h3 : 3 ∣ z ^ 2 := ⟨a ^ 2 + b ^ 2, by linarith⟩
      exact Int.Prime.dvd_pow' (by norm_num) h3
    obtain ⟨c, rfl⟩ := hz3
    have h' : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by linarith
    by_contra hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hlt : c.natAbs < N := by rw [← hN, Int.natAbs_mul]; have := Int.natAbs_pos.2 hc0; simp; omega
    exact hc0 (ih _ hlt a b c rfl h')

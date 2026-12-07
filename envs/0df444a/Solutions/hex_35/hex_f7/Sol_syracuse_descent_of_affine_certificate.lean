-- Prove2me | solution 1 for syracuse_descent_of_affine_certificate
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T05:03:22.990489+00:00
-- url     : https://prove2.me/submissions/bc2f29e1-7f8a-4f3d-ac69-2edd3b456f3c

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

open Nat

set_option autoImplicit false

namespace SyracuseAffineCertificateProof

theorem ordCompl_two_pow_mul_odd (v y : ℕ) (hy : y % 2 = 1) : ordCompl[2] (2 ^ v * y) = y := by
  have hy0 : y ≠ 0 := by omega
  have hnd : ¬ 2 ∣ y := by omega
  have hfac : (2 ^ v * y).factorization 2 = v := by
    rw [Nat.factorization_mul (by positivity) hy0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hfac]
  exact Nat.mul_div_cancel_left y (by positivity)

/-- One exact Syracuse step on a whole affine family. -/
theorem syracuseStep_affine (a b v c e j : ℕ) (hc : 3 * a + 1 = 2 ^ v * c)
    (he : 3 * b = 2 ^ v * e) (hcodd : c % 2 = 1) (heven : e % 2 = 0) :
    syracuseStep (a + b * j) = c + e * j := by
  have h1 : 3 * (a + b * j) + 1 = 2 ^ v * (c + e * j) := by
    have h2 : 3 * (a + b * j) + 1 = (3 * a + 1) + (3 * b) * j := by ring
    rw [h2, hc, he]
    ring
  have hodd : (c + e * j) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    rw [hm, mul_assoc, Nat.add_mul_mod_self_left]
    exact hcodd
  unfold syracuseStep
  rw [h1]
  exact ordCompl_two_pow_mul_odd v _ hodd

/-- `ordCompl[2]` of a multiple of a power of two is at most the cofactor. -/
theorem ordCompl_two_pow_mul_le (v y : ℕ) : ordCompl[2] (2 ^ v * y) ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have hfac : (2 ^ v * y).factorization 2 = v + y.factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hy.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [hfac, pow_add, Nat.mul_div_mul_left _ _ (by positivity)]
  exact Nat.div_le_self _ _

/-- The loose final step: a power of two dividing the whole family bounds the Syracuse image. -/
theorem syracuseStep_affine_le (a b v A B j : ℕ) (hA : 3 * a + 1 = 2 ^ v * A)
    (hB : 3 * b = 2 ^ v * B) : syracuseStep (a + b * j) ≤ A + B * j := by
  have h1 : 3 * (a + b * j) + 1 = 2 ^ v * (A + B * j) := by
    have h2 : 3 * (a + b * j) + 1 = (3 * a + 1) + (3 * b) * j := by ring
    rw [h2, hA, hB]
    ring
  unfold syracuseStep
  rw [h1]
  exact ordCompl_two_pow_mul_le v _

theorem search_sound (r K : ℕ) : ∀ (f a b j : ℕ),
    syracuseAffineCertSearch r (2 ^ K) f a b = true →
    ∃ t : ℕ, syracuseStep^[t] (a + b * j) < r + 2 ^ K * j
  | 0, a, b, j, h => by simp [syracuseAffineCertSearch] at h
  | f + 1, a, b, j, h => by
    simp only [syracuseAffineCertSearch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨hA, hB⟩ | ⟨⟨h2d, hcodd⟩, hrec⟩
    · -- loose final step
      obtain ⟨w, -, hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
        (Nat.gcd_dvd_right (Nat.gcd (3 * a + 1) (3 * b)) (2 ^ K))
      have hg1 : 2 ^ w ∣ 3 * a + 1 :=
        hw ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      have hg2 : 2 ^ w ∣ 3 * b :=
        hw ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      rw [hw] at hA hB
      refine ⟨1, ?_⟩
      rw [Function.iterate_one]
      calc syracuseStep (a + b * j)
          ≤ (3 * a + 1) / 2 ^ w + (3 * b) / 2 ^ w * j :=
            syracuseStep_affine_le a b w _ _ j (Nat.mul_div_cancel' hg1).symm
              (Nat.mul_div_cancel' hg2).symm
        _ < r + 2 ^ K * j := Nat.add_lt_add_of_lt_of_le hA (Nat.mul_le_mul_right j hB)
    · -- exact step
      obtain ⟨v, -, hv⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right (3 * a + 1) (2 ^ K))
      have hdvd : 2 ^ v ∣ 3 * a + 1 := hv ▸ Nat.gcd_dvd_left (3 * a + 1) (2 ^ K)
      rw [hv] at h2d hcodd hrec
      have hdc : 3 * a + 1 = 2 ^ v * ((3 * a + 1) / 2 ^ v) := (Nat.mul_div_cancel' hdvd).symm
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h2d
      have he : (3 * b) / 2 ^ v = 2 * m := by
        rw [hm, show 2 * 2 ^ v * m = 2 ^ v * (2 * m) by ring]
        exact Nat.mul_div_cancel_left _ (by positivity)
      have hde : 3 * b = 2 ^ v * ((3 * b) / 2 ^ v) := by
        rw [he, hm]; ring
      have heven : (3 * b) / 2 ^ v % 2 = 0 := by rw [he]; omega
      have hstep := syracuseStep_affine a b v _ _ j hdc hde hcodd heven
      obtain ⟨t, ht⟩ := search_sound r K f _ _ j hrec
      exact ⟨t + 1, by rw [Function.iterate_succ_apply, hstep]; exact ht⟩

end SyracuseAffineCertificateProof

open SyracuseAffineCertificateProof in
theorem solution (K n : ℕ)
    (hcert : syracuseAffineCertificate K (n % 2 ^ K) = true) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  simp only [syracuseAffineCertificate, Bool.and_eq_true] at hcert
  obtain ⟨t, ht⟩ := search_sound (n % 2 ^ K) K (K + 1) (n % 2 ^ K) (2 ^ K) (n / 2 ^ K) hcert.2
  rw [Nat.mod_add_div n (2 ^ K)] at ht
  exact ⟨t, ht⟩

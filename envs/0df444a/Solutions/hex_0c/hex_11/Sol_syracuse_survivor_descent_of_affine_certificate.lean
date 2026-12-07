-- Prove2me | solution 1 for syracuse_survivor_descent_of_affine_certificate
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T05:04:03.199333+00:00
-- url     : https://prove2.me/submissions/0ee59fc6-45c2-4654-9f8d-58f3d2378042

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_35.hex_f7.Thm_syracuse_descent_of_affine_certificate

open Nat

set_option autoImplicit false

namespace SyracuseSurvivorCertificate

theorem ordCompl_two_pow_mul_odd (v y : ℕ) (hy : y % 2 = 1) : ordCompl[2] (2 ^ v * y) = y := by
  have hy0 : y ≠ 0 := by omega
  have hnd : ¬ 2 ∣ y := by omega
  have hfac : (2 ^ v * y).factorization 2 = v := by
    rw [Nat.factorization_mul (by positivity) hy0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hfac]
  exact Nat.mul_div_cancel_left y (by positivity)

theorem ordCompl_two_pow_mul (v z : ℕ) (hz : z ≠ 0) : ordCompl[2] (2 ^ v * z) = ordCompl[2] z := by
  have hfac : (2 ^ v * z).factorization 2 = v + z.factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hz, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [hfac, pow_add, Nat.mul_div_mul_left _ _ (by positivity)]

/-- Inside the initial run: `T (2P - 1) = 3P - 1` when `P` is even and positive. -/
theorem step_even (P : ℕ) (hP : 0 < P) (heven : P % 2 = 0) :
    syracuseStep (2 * P - 1) = 3 * P - 1 := by
  unfold syracuseStep
  have h : 3 * (2 * P - 1) + 1 = 2 ^ 1 * (3 * P - 1) := by omega
  rw [h]
  exact ordCompl_two_pow_mul_odd 1 _ (by omega)

/-- The last step of the run: `T (2P - 1) = ordCompl[2] (3P - 1)`. -/
theorem step_last (P : ℕ) (hP : 0 < P) :
    syracuseStep (2 * P - 1) = ordCompl[2] (3 * P - 1) := by
  unfold syracuseStep
  have h : 3 * (2 * P - 1) + 1 = 2 ^ 1 * (3 * P - 1) := by omega
  rw [h]
  exact ordCompl_two_pow_mul 1 _ (by omega)

/-- The initial run of `n = 2^k q - 1`. -/
theorem run (k q : ℕ) (hq : 0 < q) :
    ∀ i : ℕ, i < k → syracuseStep^[i] (2 ^ k * q - 1) = 3 ^ i * 2 ^ (k - i) * q - 1
  | 0, _ => by simp
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', run k q hq i (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 2 := ⟨k - i - 2, by omega⟩
    have hm' : k - (i + 1) = m + 1 := by omega
    rw [hm, hm']
    have h1 : 3 ^ i * 2 ^ (m + 2) * q = 2 * (3 ^ i * 2 ^ (m + 1) * q) := by ring
    have h2 : 3 ^ (i + 1) * 2 ^ (m + 1) * q = 3 * (3 ^ i * 2 ^ (m + 1) * q) := by ring
    rw [h1, h2]
    apply step_even _ (by positivity)
    rw [show 3 ^ i * 2 ^ (m + 1) * q = 2 * (3 ^ i * 2 ^ m * q) by ring]
    exact Nat.mul_mod_right 2 _

theorem run_end (k q : ℕ) (hk : 1 ≤ k) (hq : 0 < q) :
    syracuseStep^[k] (2 ^ k * q - 1) = ordCompl[2] (3 ^ k * q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply', run (m + 1) q hq m (by omega), show m + 1 - m = 1 by omega]
  have h1 : 3 ^ m * 2 ^ 1 * q = 2 * (3 ^ m * q) := by ring
  have h2 : 3 ^ (m + 1) * q = 3 * (3 ^ m * q) := by ring
  rw [h1, h2]
  exact step_last _ (by positivity)

theorem run_ge (k q : ℕ) (hq : 0 < q) (i : ℕ) (hi : i < k) :
    2 ^ k * q - 1 ≤ syracuseStep^[i] (2 ^ k * q - 1) := by
  rw [run k q hq i hi]
  have h : 2 ^ k ≤ 3 ^ i * 2 ^ (k - i) := by
    calc 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ i * 2 ^ (k - i) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) i)
  have := Nat.mul_le_mul_right q h
  omega

end SyracuseSurvivorCertificate

open SyracuseSurvivorCertificate in
theorem solution (K k q : ℕ)
    (hk : 1 ≤ k) (hq : 0 < q)
    (hsurvives : 2 ^ k * q - 1 ≤ ordCompl[2] (3 ^ k * q - 1))
    (hcert : syracuseAffineCertificate K ((2 ^ k * q - 1) % 2 ^ K) = true) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3 ^ k * q - 1)) < 2 ^ k * q - 1 := by
  obtain ⟨t, ht⟩ := syracuse_descent_of_affine_certificate K _ hcert
  -- the first `k + 1` iterates (indices `0, …, k`) stay at or above the start
  have hkt : k < t := by
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_ge t k with h | h
    · exact absurd (run_ge k q hq t h) (by omega)
    · have : t = k := le_antisymm hle h
      subst this
      rw [run_end t q hk hq] at ht
      omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + k := ⟨t - k, by omega⟩
  refine ⟨s, ?_⟩
  rw [Function.iterate_add_apply, run_end k q hk hq] at ht
  exact ht

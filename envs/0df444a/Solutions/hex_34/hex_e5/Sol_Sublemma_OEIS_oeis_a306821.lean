-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a306821
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:36.127462+00:00
-- url     : https://prove2.me/submissions/11e62ded-14f3-4e08-9bfc-e0b4b210eb8f

import Mathlib
import Definitions.hex_10.hex_cf.Def_Sublemma_Rem_oeis_a306821

set_option autoImplicit false

open Problem

open Problem Finset

theorem key (k : ℕ) (P : Finset ℕ) (Z : ℤ) (hZ : Z = bernoulli (2 * (k + 1)) + ∑ p ∈ P, (1 : ℚ) / p)
    (hP : ∀ p ∈ P, p.Prime ∧ (p - 1) ∣ 2 * (k + 1)) (h2 : 2 ∈ P) :
    (t (2 * (k + 1))).den = A001897 (k + 1) := by
  rw [← add_sum_erase _ _ h2] at hZ
  have hc : Nat.Coprime (2 ^ (2 * k + 2) - 2 : ℤ).natAbs (∑ p ∈ P.erase 2, (1 : ℚ) / p).den := by
    refine .coprime_dvd_right (Finset.Rat.den_sum_dvd_prod_den _ _) (.prod_right fun p hp => ?_)
    obtain ⟨hp2, hp⟩ := mem_erase.1 hp
    obtain ⟨hp, d, hd⟩ := hP p hp
    rw [one_div, Rat.inv_natCast_den, if_neg hp.ne_zero, Nat.coprime_comm, hp.coprime_iff_not_dvd,
      ← Int.natCast_dvd]
    intro h
    have := (Int.ModEq.pow_card_sub_one_eq_one hp (Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm))).pow d
    rw [← pow_mul, ← hd, one_pow, Nat.cast_ofNat] at this
    have := Int.le_of_dvd one_pos (show (p : ℤ) ∣ 1 by
      rw [show (1 : ℤ) = 2 ^ (2 * (k + 1)) - 1 - (2 ^ (2 * k + 2) - 2) by ring]; exact dvd_sub this.symm.dvd h)
    have := hp.two_le
    omega
  generalize ∑ p ∈ P.erase 2, (1 : ℚ) / p = S at hZ hc
  have hs := sum_bernoulli (2 * (k + 1))
  rw [if_neg (by omega)] at hs
  have ht : t (2 * (k + 1)) - bernoulli (2 * (k + 1)) = ∑ j ∈ range (2 * (k + 1) + 1),
      ((-1) ^ (2 * (k + 1) - j) * (2 * (k + 1)).choose j * b j - (2 * (k + 1)).choose j * bernoulli j) := by
    rw [t, sum_sub_distrib, sum_range_succ (fun j => ((2 * (k + 1)).choose j : ℚ) * bernoulli j), hs]
    simp
  rw [sum_eq_add_of_mem 0 1 (by simp) (by simp) (by simp) fun j hj h => ?_] at ht
  · simp [b, bernoulli_one, pow_succ, pow_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at ht
    unfold A001897
    rw [show 2 * ((k + 1 : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show -2 * ((2 : ℚ) ^ (2 * k + 1) - 1) * bernoulli (2 * (k + 1)) =
        ((-(2 ^ (2 * k + 2) - 2) * Z + 2 ^ (2 * k + 1) - 1 : ℤ) : ℚ) + ((2 ^ (2 * k + 2) - 2 : ℤ) : ℚ) * S by
          push_cast; linear_combination (2 ^ (2 * k + 2) - 2 : ℚ) * hZ,
      Rat.intCast_add_den, Rat.mul_den, Rat.den_intCast, Rat.num_intCast, Int.natAbs_mul, one_mul,
      Nat.Coprime.gcd_eq_one (hc.mul_left S.reduced), Nat.div_one,
      show t (2 * (k + 1)) = ((Z - k - 2 : ℤ) : ℚ) - S by push_cast; linarith, Rat.intCast_sub_den]
  · rw [b, if_neg h.1, if_neg h.2, bernoulli'_eq_bernoulli]
    have : (-1 : ℚ) ^ (2 * (k + 1) - j) * (-1) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by simp at hj; omega), pow_mul]; simp
    linear_combination ((2 * (k + 1)).choose j * bernoulli j : ℚ) * this

theorem solution : ∀ n : ℕ, 0 < n → A306821 (2 * n) = A001897 n := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen (k + 1)
  exact key k _ Z hZ (fun p hp => (mem_filter.1 hp).2) (mem_filter.2 ⟨by simp, Nat.prime_two, by simp⟩)

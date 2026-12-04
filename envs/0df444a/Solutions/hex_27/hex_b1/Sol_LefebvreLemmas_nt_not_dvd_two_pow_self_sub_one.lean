-- Prove2me | solution 1 for LefebvreLemmas.nt_not_dvd_two_pow_self_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:53:03.532293+00:00
-- url     : https://prove2.me/submissions/e462f103-358e-4bff-ac42-71fab7b0c61d

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 < n) : ¬ n ∣ 2 ^ n - 1 := by
  intro h
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  set p := n.minFac with hpdef
  have := Fact.mk hp
  have hpd : p ∣ 2 ^ n - 1 := (Nat.minFac_dvd n).trans h
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : (2 : ZMod p) ^ n = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ p).2 hpd
    push_cast [h1] at this
    exact sub_eq_zero.1 this
  have hp2 : p ≠ 2 := by
    intro e
    rw [e] at hpd
    have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    omega
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hf : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
  have hdn : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h2
  have hdp : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hf
  have hd1 : orderOf (2 : ZMod p) = 1 := by
    by_contra hne
    have hd0 : orderOf (2 : ZMod p) ≠ 0 := by
      intro hd; rw [hd, zero_dvd_iff] at hdn; omega
    have := Nat.minFac_le_of_dvd (by omega) hdn
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hdp
    omega
  rw [orderOf_eq_one_iff] at hd1
  have : (1 : ZMod p) = 0 := by linear_combination hd1
  exact one_ne_zero this

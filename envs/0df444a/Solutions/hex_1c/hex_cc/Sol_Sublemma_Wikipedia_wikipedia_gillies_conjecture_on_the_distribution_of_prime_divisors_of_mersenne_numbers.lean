-- Prove2me | solution 1 for Sublemma.Wikipedia.wikipedia_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:41.762642+00:00
-- url     : https://prove2.me/submissions/d0c4341c-8172-4423-ba30-65d73d913d75

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (p q : ℕ), p.Prime → p ≠ 2 → q.Prime →
    q ∣ mersenne p → 2*p ∣ q-1 ∧ 2*p+1 ≤ q := by
  intro p q hp hpo hq hd
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hm : ((mersenne p : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (2 : ZMod q)^p = 1 := by
    unfold mersenne at hm
    have hb : 0 < (2 : ℕ)^p := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^p), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at hm
    exact sub_eq_zero.mp hm
  have h₂ : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq₂ : q ≠ 2 := by
    intro h
    subst q
    exact h₂ (ZMod.natCast_self 2)
  have h₁ : (2 : ZMod q) ≠ 1 := by
    intro h
    have he : (1 : ZMod q)+1 = 1+0 := by rw [add_zero,one_add_one_eq_two]; exact h
    exact one_ne_zero (add_left_cancel he)
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow h₁
  have hpdiv : p ∣ q-1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h₂)
  have hqeven : 2 ∣ q-1 := by
    obtain ⟨a,ha⟩ := hq.odd_of_ne_two hq₂
    exact ⟨a,by omega⟩
  have hdiv := (hp.odd_of_ne_two hpo).coprime_two_left.mul_dvd_of_dvd_of_dvd hqeven hpdiv
  have hn : 0 < q-1 := by have := hq.two_le; omega
  have hle := Nat.le_of_dvd hn hdiv
  exact ⟨hdiv,by omega⟩

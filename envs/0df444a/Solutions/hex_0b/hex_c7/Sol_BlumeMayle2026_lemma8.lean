-- Prove2me | solution 1 for BlumeMayle2026.lemma8
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:32:43.661347+00:00
-- url     : https://prove2.me/submissions/ffc066d6-6a93-438f-a563-ffb079bfcd84

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

open BlumeMayle2026 ArithmeticFunction

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem totient_sigma_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((p * q).totient : ℤ) = (p - 1) * (q - 1) ∧ (sigma 1 (p * q) : ℤ) = (p + 1) * (q + 1) := by
  have c := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul c, isMultiplicative_sigma.map_mul_of_coprime c, Nat.totient_prime hp,
    Nat.totient_prime hq]
  simp only [sigma_one_apply, hp.sum_divisors, hq.sum_divisors]
  push_cast [Nat.cast_pred hp.pos, Nat.cast_pred hq.pos]
  exact ⟨rfl, rfl⟩

theorem two_sub_mul_eq_zero {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : Even (a * b)) :
    ((2 : ℤ) - a) * (2 - b) = 0 := by
  simp only [Nat.even_mul, ha.even_iff, hb.even_iff] at h
  rcases h with rfl | rfl <;> simp

theorem solution {n h : ℕ} (hh : 0 < h) (hn : IsSqfreeSemiprime n) (hnh : IsSqfreeSemiprime (n + h))
    (hev : Even n) (hev' : Even (n + h)) : ¬ Jump n h := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hn
  obtain ⟨s, t, hs, ht, hst, he⟩ := hnh
  rintro ⟨j1, j2⟩
  rw [he] at hev' j1 j2
  obtain ⟨a1, a2⟩ := totient_sigma_two_primes hp hq hpq
  obtain ⟨b1, b2⟩ := totient_sigma_two_primes hs ht hst
  have k1 := two_sub_mul_eq_zero hp hq hev
  have k2 := two_sub_mul_eq_zero hs ht hev'
  zify at j1 j2 he
  -- Both sides have a factor 2, so equal prime sums (from `j1`, `j2`) force equal products.
  have : (h : ℤ) = 0 := by linarith
  omega

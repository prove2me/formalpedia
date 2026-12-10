-- Prove2me | solution 1 for BlumeMayle2026.lemma10
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:32:44.406814+00:00
-- url     : https://prove2.me/submissions/8a01b306-3ceb-4a41-8a32-314bbcbad1f0

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

open BlumeMayle2026 ArithmeticFunction

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem totient_sigma_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ((p * q * r).totient : ℤ) = (p - 1) * (q - 1) * (r - 1) ∧
      (sigma 1 (p * q * r) : ℤ) = (p + 1) * (q + 1) * (r + 1) := by
  have c := (Nat.coprime_primes hp hq).2 hpq
  have c' := ((Nat.coprime_primes hp hr).2 hpr).mul_left ((Nat.coprime_primes hq hr).2 hqr)
  rw [Nat.totient_mul c', Nat.totient_mul c, isMultiplicative_sigma.map_mul_of_coprime c',
    isMultiplicative_sigma.map_mul_of_coprime c, Nat.totient_prime hp, Nat.totient_prime hq,
    Nat.totient_prime hr]
  simp only [sigma_one_apply, hp.sum_divisors, hq.sum_divisors, hr.sum_divisors]
  push_cast [Nat.cast_pred hp.pos, Nat.cast_pred hq.pos, Nat.cast_pred hr.pos]
  exact ⟨rfl, rfl⟩

theorem solution {n h p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hn : n = p * q * r) (hnh : n + h = s * t * u) :
    Jump n h ↔ p + q + r = s + t + u ∧ p * q + p * r + q * r = s * t + s * u + t * u := by
  obtain ⟨a1, a2⟩ := totient_sigma_three_primes hp hq hr hpq hpr hqr
  obtain ⟨b1, b2⟩ := totient_sigma_three_primes hs ht hu hst hsu htu
  subst hn
  rw [Jump, hnh]
  zify at hnh ⊢
  rw [a1, a2, b1, b2]
  constructor <;> rintro ⟨e1, e2⟩ <;> constructor <;> linarith

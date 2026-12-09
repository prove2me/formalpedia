-- Prove2me | solution 1 for PrimeEndings.Wheel30.prime_survives
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:53:29.22256+00:00
-- url     : https://prove2.me/submissions/09b6e674-d85b-4582-9c70-3c60c4efffe7

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

theorem aux_prime_survives (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : survives p := by
  have h2 : ¬ 2 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬ 3 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 3 h; omega
  have h5' : ¬ 5 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 5 h; omega
  unfold survives
  omega

theorem solution (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : survives p :=
  aux_prime_survives p hp h5

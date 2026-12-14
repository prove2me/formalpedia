-- Prove2me | solution 1 for PrimeEndings.R27_loop_description
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:59:11.015451+00:00
-- url     : https://prove2.me/submissions/07d74f94-b168-4b6f-847d-ffb87677dfe5

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs

set_option autoImplicit false

namespace R27Aux

lemma alive_of_prime (P q : ℕ) (hq : q.Prime) (h5 : 5 < q) : PrimeEndings.Alive P q := by
  refine ⟨h5, ?_, ?_⟩
  · have h2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
    have h5' : Nat.Coprime q 5 := (Nat.coprime_primes hq Nat.prime_five).mpr (by omega)
    have h10 : Nat.Coprime q (2 * 5) := Nat.Coprime.mul_right h2 h5'
    simpa using h10
  · intro r k hr h3 _ _ _ hrk hrkq
    have := (Nat.prime_mul_iff.mp (hrkq ▸ hq))
    omega

end R27Aux

theorem solution (P p x m : ℕ) (hP : 3 ≤ P) (hPp : P < p)
    (hmin : ∀ m, P < m → m < p → ¬ PrimeEndings.Alive P m) (hx : x < p * p) (hm : m ≤ x)
    (ha : PrimeEndings.Alive P m) (hp : p.Prime) (h5p : 5 < p) :
    m.Prime ∧ PrimeEndings.Alive P p := by
  refine ⟨?_, R27Aux.alive_of_prime P p hp h5p⟩
  by_contra hnp
  obtain ⟨h5m, hcop, hno⟩ := ha
  have hm1 : m ≠ 1 := by omega
  set a := m.minFac with ha_def
  have hapr : a.Prime := Nat.minFac_prime hm1
  have hadvd : a ∣ m := Nat.minFac_dvd m
  have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ := hadvd
  have hab : a ≤ b := by
    by_contra h
    push_neg at h
    have : a * b < a * a := Nat.mul_lt_mul_of_pos_left h hapr.pos
    nlinarith
  have hbc : Nat.Coprime b 10 := Nat.Coprime.coprime_dvd_left ⟨a, by rw [hb]; ring⟩ hcop
  have hac : Nat.Coprime a 10 := Nat.Coprime.coprime_dvd_left ⟨b, hb⟩ hcop
  have ha2 : a ≠ 2 := by
    rintro h; rw [h] at hac; revert hac; decide
  have ha5 : a ≠ 5 := by
    rintro h; rw [h] at hac; revert hac; decide
  have ha3 : 3 ≤ a := by have := hapr.two_le; omega
  by_cases hle : a ≤ P
  · exact hno a b hapr ha3 ha5 hle hbc hab hb.symm
  · push_neg at hle
    have hlt : a < p := by
      by_contra h
      push_neg at h
      nlinarith
    have ha4 : a ≠ 4 := by
      rintro h; rw [h] at hapr; exact absurd hapr (by norm_num)
    exact hmin a hle hlt (R27Aux.alive_of_prime P a hapr (by omega))

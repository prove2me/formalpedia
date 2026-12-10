-- Prove2me | solution 1 for BlumeMayle2026.theorem1
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:34:54.392816+00:00
-- url     : https://prove2.me/submissions/28101f40-4ca7-4ef6-8363-f29f37cdebd4

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_86.hex_c1.Thm_BlumeMayle2026_lemma5
import Theorems.hex_a5.hex_a7.Thm_BlumeMayle2026_lemma6
import Theorems.hex_d6.hex_d4.Thm_BlumeMayle2026_lemma7
import Theorems.hex_d7.hex_a5.Thm_BlumeMayle2026_prop9
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

/-- A squarefree composite that is not a semiprime has at least two odd prime factors, and if it
has exactly two then it is an even product of three distinct primes. -/
theorem two_le_numOddPrimeFactors {n : ℕ} (hn : Squarefree n) (hc : IsComposite n)
    (hs : ¬ IsSqfreeSemiprime n) : 2 ≤ numOddPrimeFactors n ∧
      (¬ 3 ≤ numOddPrimeFactors n → IsProdThreeDistinctPrimes n ∧ Even n) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hn
  have hmem : ∀ {s : Finset ℕ}, n.primeFactors = s → ∀ x ∈ s, x.Prime := fun hs x hx =>
    Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hodd : numOddPrimeFactors n = (n.primeFactors.erase 2).card := by
    rw [numOddPrimeFactors, Finset.filter_ne']
  have hk : 3 ≤ n.primeFactors.card := by
    by_contra hk
    obtain h | h | h : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h; have := hc.1; omega
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      rw [hx, Finset.prod_singleton] at hprod
      exact hc.2 (hprod ▸ hmem hx x (by simp))
    · obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.1 h
      rw [hx, Finset.prod_pair hxy] at hprod
      exact hs ⟨x, y, hmem hx x (by simp), hmem hx y (by simp), hxy, hprod.symm⟩
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  refine ⟨by omega, fun h3 => ?_⟩
  have h2 : 2 ∈ n.primeFactors := by
    by_contra h2
    rw [Finset.erase_eq_of_notMem h2] at hodd
    omega
  rw [hodd, Finset.card_erase_of_mem h2] at h3
  obtain ⟨x, y, z, hxy, hxz, hyz, hx⟩ :=
    Finset.card_eq_three.1 (by omega : n.primeFactors.card = 3)
  rw [hx, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz, ← mul_assoc] at hprod
  exact ⟨⟨x, y, z, hmem hx x (by simp), hmem hx y (by simp), hmem hx z (by simp), hxy, hxz, hyz,
    hprod.symm⟩, even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h2)⟩

theorem solution (n h : ℕ) (hh : 0 < h) (h8 : ¬ 8 ∣ h) (hn : Squarefree n) (hnc : IsComposite n)
    (hnh : Squarefree (n + h)) (hnhc : IsComposite (n + h)) :
    (Jump n h ↔ ∃ p a b : ℕ, b < a ∧ 0 < b ∧ p.Prime ∧ (p + a - b).Prime ∧ (p + a + b).Prime ∧
      (p + 2 * a).Prime ∧ n = p * (p + 2 * a) ∧ n + h = (p + a - b) * (p + a + b)) ∧
    (∀ p a b : ℕ, b < a → n = p * (p + 2 * a) → n + h = (p + a - b) * (p + a + b) →
      h = a ^ 2 - b ^ 2) ∧
    (Jump n h → 12 ≤ h) := by
  have semi : Jump n h → IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + h) := fun hj => by
    have l5 := lemma5 n h hh hn hnc hnh hnhc hj
    by_contra hcon
    obtain ⟨a1, a2⟩ := two_le_numOddPrimeFactors hn hnc fun h1 => hcon ⟨h1, l5.1 h1⟩
    obtain ⟨b1, b2⟩ := two_le_numOddPrimeFactors hnh hnhc fun h2 => hcon ⟨l5.2 h2, h2⟩
    by_cases h3 : 3 ≤ numOddPrimeFactors n ∨ 3 ≤ numOddPrimeFactors (n + h)
    · exact h8 (lemma7 n h hh hn hnh hj a1 b1 h3)
    · rw [not_or] at h3
      exact lemma6 hh (a2 h3.1).1 (b2 h3.2).1 (a2 h3.1).2 (b2 h3.2).2 hj
  have fwd := fun hj => (prop9 hh (semi hj).1 (semi hj).2).1.1 hj
  have hsq : ∀ p a b : ℕ, b < a → n = p * (p + 2 * a) → n + h = (p + a - b) * (p + a + b) →
      h = a ^ 2 - b ^ 2 := by
    rintro p a b hba rfl hnh'
    obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    rw [show p + (b + c) - b = p + c by omega] at hnh'
    have : h + b ^ 2 = (b + c) ^ 2 := by nlinarith
    omega
  refine ⟨⟨fwd, ?_⟩, hsq, fun hj => ?_⟩
  · rintro ⟨p, a, b, hba, hb, hp, h1, h2, h3, hn', hnh'⟩
    exact (prop9 hh ⟨p, _, hp, h3, by omega, hn'⟩ ⟨_, _, h1, h2, by omega, hnh'⟩).1.2
      ⟨p, a, b, hba, hb, hp, h1, h2, h3, hn', hnh'⟩
  · obtain ⟨p, a, b, hba, hb, hp, h1, -, h3, hn', hnh'⟩ := fwd hj
    have := hsq p a b hba hn' hnh'
    have := hp.two_le
    have := hp.eq_two_or_odd
    have := h1.eq_two_or_odd
    have := h3.eq_two_or_odd
    -- `p` is odd since `p + 2a` is prime, so `a - b` is even and `h = 4s(s + b)` with `a = b + 2s`.
    obtain ⟨s, rfl⟩ : ∃ s, a = b + 2 * s := ⟨(a - b) / 2, by omega⟩
    have : (b + 2 * s) ^ 2 = b ^ 2 + 4 * (s * (s + b)) := by ring
    have : 2 ≤ s * (s + b) := by nlinarith [(by omega : 1 ≤ s)]
    omega

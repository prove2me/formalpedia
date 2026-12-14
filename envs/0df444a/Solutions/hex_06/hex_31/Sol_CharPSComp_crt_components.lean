-- Prove2me | solution 1 for CharPSComp.crt_components
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:11:52.416898+00:00
-- url     : https://prove2.me/submissions/49b5c312-cb8f-4492-8e2e-0daaf5abbcc7

import Mathlib
import Definitions.hex_39.hex_29.Def_CharPSComp_crtIdem

open CharPSComp

namespace P2M_06312d8c

theorem ppart_dvd (c p : ℕ) : ppart c p ∣ c := Nat.ordProj_dvd c p

theorem ppart_pos (c p : ℕ) (hp : p.Prime) : 0 < ppart c p := pow_pos hp.pos _

theorem ppart_mul_div (c p : ℕ) : ppart c p * (c / ppart c p) = c :=
  Nat.mul_div_cancel' (ppart_dvd c p)

theorem coprime_ppart {c p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime (ppart c p) (ppart c q) := by
  unfold ppart
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)

theorem ppart_dvd_div {c p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ppart c q ∣ c / ppart c p := by
  have h1 : ppart c q ∣ ppart c p * (c / ppart c p) := by
    rw [ppart_mul_div]; exact ppart_dvd c q
  exact (coprime_ppart hq hp (Ne.symm hpq)).dvd_of_dvd_mul_left h1

theorem prod_ppart {c : ℕ} (hc : c ≠ 0) : ∏ p ∈ c.primeFactors, ppart c p = c := by
  have := Nat.prod_factorization_pow_eq_self hc
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this

end P2M_06312d8c

open P2M_06312d8c in
theorem solution {R : Type*} [CommRing R] (c : ℕ) (hc : 2 ≤ c) [CharP R c] (u : ℕ → ℤ)
    (hu : ∀ p ∈ c.primeFactors,
      (((c / ppart c p : ℕ) : ℤ) * u p) ≡ 1 [ZMOD (ppart c p : ℤ)]) :
    (∀ p ∈ c.primeFactors, ∀ p' ∈ c.primeFactors, p ≠ p' →
        (ppart c p' : ℤ) ∣ ((c / ppart c p : ℕ) : ℤ) * u p) ∧
      ∑ p ∈ c.primeFactors, crtIdem R c p (u p) = 1 ∧
      (∀ p ∈ c.primeFactors, crtIdem R c p (u p) ^ 2 = crtIdem R c p (u p)) ∧
      (∀ p ∈ c.primeFactors, ∀ p' ∈ c.primeFactors, p ≠ p' →
        crtIdem R c p (u p) * crtIdem R c p' (u p') = 0) ∧
      (∀ p ∈ c.primeFactors, ∀ a : R,
        crtIdem R c p (u p) * (crtIdem R c p (u p) * a) = crtIdem R c p (u p) * a) ∧
      (∀ p ∈ c.primeFactors, ∀ s : ℤ,
        (s : R) * crtIdem R c p (u p) = 0 ↔ (ppart c p : ℤ) ∣ s) := by
  have hc0 : c ≠ 0 := by omega
  set ε : ℕ → ℤ := fun p => ((c / ppart c p : ℕ) : ℤ) * u p with hε
  have hcast : ∀ p, crtIdem R c p (u p) = ((ε p : ℤ) : R) := fun p => rfl
  have h1 : ∀ p ∈ c.primeFactors, ∀ p' ∈ c.primeFactors, p ≠ p' →
      (ppart c p' : ℤ) ∣ ε p := by
    intro p hp p' hp' hne
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpp' := Nat.prime_of_mem_primeFactors hp'
    exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (ppart_dvd_div hpp hpp' hne)) _
  have hcd : ∀ p, (c : ℤ) = (ppart c p : ℤ) * ((c / ppart c p : ℕ) : ℤ) := by
    intro p; exact_mod_cast (ppart_mul_div c p).symm
  have hz : ∀ x : ℤ, (x : R) = 0 ↔ (c : ℤ) ∣ x := fun x => CharP.intCast_eq_zero_iff R c x
  have hu' : ∀ p ∈ c.primeFactors, (ppart c p : ℤ) ∣ ε p - 1 := by
    intro p hp
    exact Int.ModEq.dvd (hu p hp).symm
  have hidem : ∀ p ∈ c.primeFactors, (c : ℤ) ∣ ε p * (ε p - 1) := by
    intro p hp
    rw [hcd p, mul_comm (ppart c p : ℤ)]
    exact mul_dvd_mul (dvd_mul_right _ _) (hu' p hp)
  have horth : ∀ p ∈ c.primeFactors, ∀ p' ∈ c.primeFactors, p ≠ p' →
      (c : ℤ) ∣ ε p * ε p' := by
    intro p hp p' hp' hne
    rw [hcd p, mul_comm (ppart c p : ℤ)]
    exact mul_dvd_mul (dvd_mul_right _ _) (h1 p' hp' p hp (Ne.symm hne))
  have hsum : (c : ℤ) ∣ (∑ p ∈ c.primeFactors, ε p) - 1 := by
    have hprod : (∏ p ∈ c.primeFactors, (ppart c p : ℤ)) = c := by
      exact_mod_cast prod_ppart hc0
    rw [← hprod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp p' hp' hne
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]
        exact coprime_ppart (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hp') hne)
    · intro p' hp'
      rw [← Finset.add_sum_erase _ _ hp']
      have : (∑ x ∈ c.primeFactors.erase p', ε x) + (ε p' - 1) =
          ε p' + ∑ x ∈ c.primeFactors.erase p', ε x - 1 := by ring
      rw [← this]
      apply dvd_add
      · apply Finset.dvd_sum
        intro p hp
        exact h1 p (Finset.mem_of_mem_erase hp) p' hp' (Finset.ne_of_mem_erase hp)
      · exact hu' p' hp'
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((∑ p ∈ c.primeFactors, ε p - 1 : ℤ) : R) = 0 := (hz _).mpr hsum
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_one, sub_eq_zero] at this
    simpa [hcast] using this
  · intro p hp
    have : ((ε p * (ε p - 1) : ℤ) : R) = 0 := (hz _).mpr (hidem p hp)
    rw [hcast]; push_cast at this ⊢
    linear_combination this
  · intro p hp p' hp' hne
    have : ((ε p * ε p' : ℤ) : R) = 0 := (hz _).mpr (horth p hp p' hp' hne)
    rw [hcast, hcast]; push_cast at this ⊢; exact this
  · intro p hp a
    have : ((ε p * (ε p - 1) : ℤ) : R) = 0 := (hz _).mpr (hidem p hp)
    rw [hcast]; push_cast at this
    linear_combination a * this
  · intro p hp s
    rw [hcast, ← Int.cast_mul, hz]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdpos : (0 : ℤ) < ((c / ppart c p : ℕ) : ℤ) := by
      have := Nat.div_pos (Nat.le_of_dvd (by omega) (ppart_dvd c p)) (ppart_pos c p hpp)
      exact_mod_cast this
    have hcop : IsCoprime (u p) (ppart c p : ℤ) := by
      obtain ⟨k, hk⟩ := hu' p hp
      exact ⟨((c / ppart c p : ℕ) : ℤ), -k, by simp only [hε] at hk; linear_combination hk⟩
    have hse : s * ε p = s * u p * ((c / ppart c p : ℕ) : ℤ) := by simp only [hε]; ring
    constructor
    · intro hdiv
      rw [hcd p, hse] at hdiv
      have h2 := (mul_dvd_mul_iff_right hdpos.ne').mp hdiv
      exact hcop.symm.dvd_of_dvd_mul_right h2
    · intro hdiv
      rw [hcd p, hse]
      exact mul_dvd_mul (Dvd.dvd.mul_right hdiv _) dvd_rfl

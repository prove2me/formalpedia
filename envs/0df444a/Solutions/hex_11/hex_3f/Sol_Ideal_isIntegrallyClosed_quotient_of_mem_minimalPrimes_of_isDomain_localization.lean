-- Prove2me | solution 1 for Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:56.651904+00:00
-- url     : https://prove2.me/submissions/617dd419-7da4-4dc4-8876-7e674cac6bd7

import Mathlib
import Theorems.hex_c5.hex_d7.Thm_Ideal_eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

/-- Quotients by minimal primes of a normal ring are integrally closed -/
theorem _root_.solution
    (B : Type*) [CommRing B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (p : Ideal B) [p.IsPrime] (hp : p ∈ minimalPrimes B) :
    IsIntegrallyClosed (B ⧸ p) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro Q' _ _
  let Q : Ideal B := Q'.comap (Ideal.Quotient.mk p)
  have hQmax : Q.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨hdom, hic⟩ := hB Q
  have hpQ : p ≤ Q := fun x hx => by
    change Ideal.Quotient.mk p x ∈ Q'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q'.zero_mem
  have hker : p = RingHom.ker (algebraMap B (Localization.AtPrime Q)) :=
    Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes Q hp hpQ
  let φ : B ⧸ p →+* Localization.AtPrime Q :=
    Ideal.Quotient.lift p (algebraMap B (Localization.AtPrime Q)) (fun a ha => by
      rw [hker] at ha
      exact ha)
  have hφ : ∀ b : B, φ (Ideal.Quotient.mk p b) = algebraMap B (Localization.AtPrime Q) b :=
    fun b => rfl
  have hcompl : ∀ b : B, Ideal.Quotient.mk p b ∈ Q'.primeCompl ↔ b ∈ Q.primeCompl :=
    fun b => Iff.rfl
  let : Algebra (B ⧸ p) (Localization.AtPrime Q) := φ.toAlgebra
  have halg : ∀ c : B ⧸ p, algebraMap (B ⧸ p) (Localization.AtPrime Q) c = φ c := fun c => rfl
  have : IsLocalization.AtPrime (Localization.AtPrime Q) Q' := by
    change IsLocalization Q'.primeCompl (Localization.AtPrime Q)
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [halg, hφ]
      exact IsLocalization.map_units (Localization.AtPrime Q) (⟨b, (hcompl b).mp hy⟩ : Q.primeCompl)
    · intro z
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj Q.primeCompl z
      refine ⟨(Ideal.Quotient.mk p b, ⟨Ideal.Quotient.mk p s, (hcompl s).mpr s.2⟩), ?_⟩
      change z * algebraMap (B ⧸ p) (Localization.AtPrime Q) (Ideal.Quotient.mk p s)
        = algebraMap (B ⧸ p) (Localization.AtPrime Q) (Ideal.Quotient.mk p b)
      rw [halg, halg, hφ, hφ]
      exact hbs
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [halg, halg, hφ, hφ] at hxy
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hxy
      refine ⟨⟨Ideal.Quotient.mk p c, (hcompl c).mpr c.2⟩, ?_⟩
      change Ideal.Quotient.mk p c * Ideal.Quotient.mk p a
        = Ideal.Quotient.mk p c * Ideal.Quotient.mk p b
      rw [← map_mul, ← map_mul, hc]
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv Q'.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime Q')).toRingEquiv

end

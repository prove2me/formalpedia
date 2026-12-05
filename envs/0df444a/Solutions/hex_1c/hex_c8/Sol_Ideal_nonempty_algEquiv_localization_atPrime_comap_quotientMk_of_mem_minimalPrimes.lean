-- Prove2me | solution 1 for Ideal.nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:57.839793+00:00
-- url     : https://prove2.me/submissions/b2099cc7-171b-4dd4-92fe-80897b8f3efd

import Mathlib
import Theorems.hex_c5.hex_d7.Thm_Ideal_eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Ideal.nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

/-- Local rings of a quotient by a minimal prime -/
theorem _root_.solution
    (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal], IsDomain (Localization.AtPrime Q))
    {p : Ideal B} (hp : p ∈ minimalPrimes B) (Q' : Ideal (B ⧸ p)) [Q'.IsPrime] :
    Nonempty (Localization.AtPrime (Q'.comap (Ideal.Quotient.mk p)) ≃ₐ[R]
      Localization.AtPrime Q') := by
  let Q : Ideal B := Q'.comap (Ideal.Quotient.mk p)
  have hpQ : p ≤ Q := fun x hx => by
    change Ideal.Quotient.mk p x ∈ Q'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q'.zero_mem

  have hker : ∀ a ∈ p, algebraMap B (Localization.AtPrime Q) a = 0 := by
    intro a ha
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q (Ideal.IsPrime.ne_top inferInstance)
    have := hM
    have := hB M
    have hkM : p = RingHom.ker (algebraMap B (Localization.AtPrime M)) :=
      Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes M hp (hpQ.trans hQM)
    have ha' : a ∈ RingHom.ker (algebraMap B (Localization.AtPrime M)) := hkM ▸ ha
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff M.primeCompl] at ha'
    obtain ⟨t, ht⟩ := ha'
    rw [IsLocalization.map_eq_zero_iff Q.primeCompl]
    exact ⟨⟨t, fun h => t.2 (hQM h)⟩, ht⟩

  let φ : B ⧸ p →+* Localization.AtPrime Q :=
    Ideal.Quotient.lift p (algebraMap B (Localization.AtPrime Q)) hker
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

  let e₀ : Localization.AtPrime Q ≃ₐ[B ⧸ p] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q'.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Q')
  have hR : ∀ r : R, e₀.toRingEquiv (algebraMap R (Localization.AtPrime Q) r)
      = algebraMap R (Localization.AtPrime Q') r := by
    intro r
    have h1 : algebraMap R (Localization.AtPrime Q) r
        = algebraMap (B ⧸ p) (Localization.AtPrime Q) (algebraMap R (B ⧸ p) r) := by
      rw [halg, show algebraMap R (B ⧸ p) r = Ideal.Quotient.mk p (algebraMap R B r) from rfl, hφ]
      exact IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q) r
    change e₀ (algebraMap R (Localization.AtPrime Q) r) = _
    rw [h1, AlgEquiv.commutes]
    exact (IsScalarTower.algebraMap_apply R (B ⧸ p) (Localization.AtPrime Q') r).symm
  exact ⟨AlgEquiv.ofRingEquiv hR⟩

end

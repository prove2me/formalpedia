-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.psi_univHomeo_of_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:20:12.991516+00:00
-- url     : https://prove2.me/submissions/2dd61549-166d-4cd1-b1f9-16d4f974a160

import Mathlib
import Theorems.hex_cf.hex_dd.Thm_WeilConjectures_TraceFormula_Finiteness_pow_eq_zero_of_rho_eq_zero
import Theorems.hex_50.hex_bc.Thm_WeilConjectures_TraceFormula_Finiteness_rho_pow_mem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.psi_univHomeo_of_sandwich`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

include hFX hFX' hk hk' in

/-- The map of strict henselizations along a Frobenius sandwich -/
theorem _root_.solution :
    IsIntegralHom (WeilConjectures.Etale.ShStalk.psi g s') ∧ UniversallyInjective (WeilConjectures.Etale.ShStalk.psi g s') ∧ Surjective (WeilConjectures.Etale.ShStalk.psi g s') := by
  have hG := rho_pow_mem g fX k hFX' hk' s'
  have hK := pow_eq_zero_of_rho_eq_zero g fX k hFX hFX' hk hk' s'

  obtain ⟨C, e', he', ψ, h, -, -⟩ := exists_ιR s' 0
  let ζ : CommRingCat.of (ZMod p) ⟶ OSh s' :=
    Spec.preimage (e' ≫ g ≫ fX) ≫ ιR s' C e' ψ h
  refine ⟨?_, ?_, ?_⟩
  · refine IsIntegralHom.SpecMap_iff.2 fun y ↦ ?_
    obtain ⟨x, hx⟩ := hG y
    refine ⟨Polynomial.X ^ p ^ N - Polynomial.C x, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C x (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hx, sub_self]
  · refine ((tfae_universallyInjective (WeilConjectures.Etale.ShStalk.psi g s')).out 0 1).2 ?_
    intro K _ a b hab
    dsimp only at hab
    rw [WeilConjectures.Etale.ShStalk.psi, ← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp,
      ← Spec.map_comp] at hab
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective hab)
    have : CharP K p := charP_of_injective_ringHom (ζ ≫ Spec.preimage a).hom.injective p
    have : ExpChar K p := ExpChar.prime Fact.out
    apply CommRingCat.hom_ext
    ext y
    obtain ⟨x, hx⟩ := hG y
    apply (iterateFrobenius K p N).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hx]
    exact congrArg (fun φ : _ →+* K ↦ φ x) h'
  · refine ⟨fun P ↦ ?_⟩
    let _ : Algebra (OSh (s' ≫ g)) (OSh s') := (rho g s').hom.toAlgebra
    have : Algebra.IsIntegral (OSh (s' ≫ g)) (OSh s') := ⟨fun y ↦ by
      obtain ⟨x, hx⟩ := hG y
      refine ⟨Polynomial.X ^ p ^ N - Polynomial.C x, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C x (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        change y ^ p ^ N - rho g s' x = 0
        rw [hx, sub_self]⟩
    have : P.asIdeal.IsPrime := P.isPrime
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := OSh s')
      P.asIdeal ⊥ (by
        intro x hx
        have h0 : rho g s' x = 0 := hx
        exact P.isPrime.mem_of_pow_mem _ (by rw [hK x h0]; exact zero_mem _))
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end

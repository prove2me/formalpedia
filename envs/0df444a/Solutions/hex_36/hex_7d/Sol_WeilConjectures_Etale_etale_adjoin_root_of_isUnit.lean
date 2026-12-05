-- Prove2me | solution 1 for WeilConjectures.Etale.etale_adjoin_root_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:09.63774+00:00
-- url     : https://prove2.me/submissions/98a8b6e4-ae7d-4a5c-8f99-33eac1ea0d8b

import Mathlib
import Theorems.hex_f3.hex_72.Thm_WeilConjectures_Etale_etale_quotient_minimalPrime
import Theorems.hex_38.hex_39.Thm_WeilConjectures_Etale_mem_minimalPrimes_of_comap_eq_bot
import Theorems.hex_40.hex_90.Thm_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_adjoin_root_of_isUnit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Adjoining an n-th root of a unit to a normal domain -/
theorem _root_.solution (E F₂ : Type) [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    [IsNoetherianRing E] [Field F₂] [Algebra E F₂] [FaithfulSMul E F₂] (n : ℕ)
    (hn : IsUnit (n : E)) (u : E) (hu : IsUnit u) (w : F₂) (hw : w ^ n = algebraMap E F₂ u) :
    Algebra.Etale E (Algebra.adjoin E {w}) ∧ Module.Finite E (Algebra.adjoin E {w}) ∧
      IsNoetherianRing (Algebra.adjoin E {w}) ∧ IsIntegrallyClosed (Algebra.adjoin E {w}) := by
  classical
  set f : E[X] := X ^ n - C u with hf
  obtain ⟨hetT, hfinT⟩ := AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit n u hn hu
  haveI : Algebra.Etale E (AdjoinRoot f) := hetT
  haveI : Module.Finite E (AdjoinRoot f) := hfinT
  have hroot : aeval w f = 0 := by
    rw [hf, map_sub, map_pow, aeval_X, aeval_C, hw, sub_self]
  let φ : AdjoinRoot f →ₐ[E] F₂ := AdjoinRoot.liftAlgHom f (Algebra.ofId E F₂) w hroot
  have hφmk : ∀ p : E[X], φ (AdjoinRoot.mk f p) = aeval w p := fun p ↦ by
    rfl
  have hrange : φ.range = Algebra.adjoin E {w} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      exact ⟨p, (hφmk p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨AdjoinRoot.mk f p, hφmk p⟩

  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hcomap : (RingHom.ker φ).comap (algebraMap E (AdjoinRoot f)) = ⊥ := by
    refine le_bot_iff.mp fun s hs ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes] at hs
    rw [Ideal.mem_bot]
    exact (FaithfulSMul.algebraMap_injective E F₂) (hs.trans (map_zero _).symm)
  have hmin := mem_minimalPrimes_of_comap_eq_bot (E := E) (RingHom.ker φ) hcomap
  obtain ⟨hetQ, hfinQ⟩ := etale_quotient_minimalPrime E (AdjoinRoot f) (RingHom.ker φ) hmin

  have hker : RingHom.ker φ.rangeRestrict = RingHom.ker φ := AlgHom.ker_rangeRestrict φ
  let e₁ : (AdjoinRoot f ⧸ RingHom.ker φ) ≃ₐ[E] φ.range :=
    (Ideal.quotientEquivAlgOfEq E hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective)
  let e : (AdjoinRoot f ⧸ RingHom.ker φ) ≃ₐ[E] Algebra.adjoin E {w} :=
    e₁.trans (Subalgebra.equivOfEq _ _ hrange)
  haveI : Algebra.Etale E (AdjoinRoot f ⧸ RingHom.ker φ) := hetQ
  haveI : Module.Finite E (AdjoinRoot f ⧸ RingHom.ker φ) := hfinQ
  haveI het : Algebra.Etale E (Algebra.adjoin E {w}) := Algebra.Etale.of_equiv e
  haveI hfin : Module.Finite E (Algebra.adjoin E {w}) := Module.Finite.equiv e.toLinearEquiv
  haveI : IsNoetherianRing (Algebra.adjoin E {w}) := Algebra.FiniteType.isNoetherianRing E _
  refine ⟨het, hfin, inferInstance, ?_⟩
  refine IsIntegrallyClosed.of_localization_maximal fun m _ hm ↦ ?_
  haveI := hm.isPrime
  exact (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime E
    (Algebra.adjoin E {w}) m (Localization.AtPrime m)).2

end WeilConjectures.Etale
end

end

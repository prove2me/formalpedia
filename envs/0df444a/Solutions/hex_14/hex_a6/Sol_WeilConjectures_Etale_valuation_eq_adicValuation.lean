-- Prove2me | solution 1 for WeilConjectures.Etale.valuation_eq_adicValuation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:46.227627+00:00
-- url     : https://prove2.me/submissions/eab28d6d-73bc-4662-8995-e787f3981c81

import Mathlib
import Definitions.hex_96.hex_77.Def_WeilConjectures_Etale_PlaceCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.valuation_eq_adicValuation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

variable [SmoothOfRelativeDimension 1 c]

/-- The valuation of a place agrees with the adic valuation of the corresponding prime -/
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : X)
    (hx : x ∈ U) (hq : (hU.primeIdealOf ⟨x, hx⟩).asIdeal ≠ ⊥) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    letI := isDedekindDomain_affine c hU
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk x) X.functionField).range = v.toValuationSubring.toSubring →
      ∀ f : X.functionField,
        (⟨(hU.primeIdealOf ⟨x, hx⟩).asIdeal, inferInstance, hq⟩ :
          HeightOneSpectrum Γ(X, U)).valuation X.functionField f = v.adicValuation f := by
  letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  letI := isDedekindDomain_affine c hU
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  intro v hv f
  let q : HeightOneSpectrum Γ(X, U) := ⟨(hU.primeIdealOf ⟨x, hx⟩).asIdeal, inferInstance, hq⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have := functionField_isScalarTower X U ⟨x, hx⟩
  let e1 : Localization.AtPrime q.asIdeal ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv q.asIdeal.primeCompl _ _).toRingEquiv
  let e : Localization.AtPrime q.asIdeal ≃+* v.toValuationSubring :=
    e1.trans (stalkEquivPlace x hv)
  have he : ∀ a : Γ(X, U),
      (e (algebraMap _ (Localization.AtPrime q.asIdeal) a) : X.functionField) =
        algebraMap Γ(X, U) X.functionField a := fun a ↦ by
    change algebraMap (X.presheaf.stalk x) X.functionField
      ((IsLocalization.algEquiv q.asIdeal.primeCompl _ _) (algebraMap _ _ a)) = _
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ q.ne_bot _
  have hhos : v.heightOneSpectrum = Curve.maxHOS v.toValuationSubring :=
    HeightOneSpectrum.ext rfl
  have hint : ∀ a : Γ(X, U), q.intValuation a = v.adicValuation (algebraMap _ X.functionField a) :=
    fun a ↦ by
      rw [← Curve.intValuation_localization q, ← Curve.intValuation_ringEquiv e, ← he,
        AlgebraicCurve.Place.adicValuation_coe, hhos]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) f
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint, hint]

end WeilConjectures.Etale
end

end

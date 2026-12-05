-- Prove2me | solution 1 for WeilConjectures.Etale.isSeparable_maximalIdeal_of_isSeparable_under
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:02.207989+00:00
-- url     : https://prove2.me/submissions/951e5116-a5d0-4934-8377-cbe96ba46dab

import Mathlib
import Theorems.hex_24.hex_b7.Thm_WeilConjectures_Etale_isSeparable_residueField_of_ringEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isSeparable_maximalIdeal_of_isSeparable_under`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

/-- Separability of residue fields at a localized prime -/
theorem _root_.solution
    {A BA : Type*} [CommRing A] [IsLocalRing A] [CommRing BA] [Algebra A BA]
    (m : Ideal BA) [m.IsPrime] (hm : m.under A = maximalIdeal A)
    [IsLocalHom (algebraMap A (Localization.AtPrime m))]
    (hsep : letI := Localization.AtPrime.algebraOfLiesOver (m.under A) m
      Algebra.IsSeparable (m.under A).ResidueField m.ResidueField) :
    letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A)
      (maximalIdeal (Localization.AtPrime m))
    Algebra.IsSeparable (maximalIdeal A).ResidueField
      (maximalIdeal (Localization.AtPrime m)).ResidueField := by
  let _ := Localization.AtPrime.algebraOfLiesOver (m.under A) m
  let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A)
      (maximalIdeal (Localization.AtPrime m))

  have hloc : IsLocalization (m.under A).primeCompl (Localization.AtPrime (maximalIdeal A)) := by
    have hsub : (maximalIdeal A).primeCompl = (m.under A).primeCompl := by
      ext x; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hm]
    have h0 : IsLocalization (maximalIdeal A).primeCompl (Localization.AtPrime (maximalIdeal A)) :=
      inferInstance
    exact hsub ▸ h0
  let φ : Localization.AtPrime (m.under A) ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
    IsLocalization.algEquiv (m.under A).primeCompl _ _

  let ψ : Localization.AtPrime m ≃ₐ[Localization.AtPrime m]
      Localization.AtPrime (maximalIdeal (Localization.AtPrime m)) :=
    IsLocalization.atUnits (Localization.AtPrime m)
      (maximalIdeal (Localization.AtPrime m)).primeCompl
      (S := Localization.AtPrime (maximalIdeal (Localization.AtPrime m))) fun x hx => by
      show IsUnit x
      by_contra h
      exact hx ((mem_maximalIdeal x).2 h)
  have hc : (algebraMap (Localization.AtPrime (maximalIdeal A))
      (Localization.AtPrime (maximalIdeal (Localization.AtPrime m)))).comp φ.toRingEquiv.toRingHom =
      ψ.toRingEquiv.toRingHom.comp (algebraMap (Localization.AtPrime (m.under A))
        (Localization.AtPrime m)) := by
    refine IsLocalization.ringHom_ext (m.under A).primeCompl (RingHom.ext fun a => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      Localization.localRingHom_to_map, Localization.localRingHom_to_map]
    exact (congrArg _ (IsScalarTower.algebraMap_apply A BA (Localization.AtPrime m) a)).trans
      (ψ.commutes _).symm
  exact isSeparable_residueField_of_ringEquiv φ.toRingEquiv ψ.toRingEquiv hc

end WeilConjectures.Etale

end

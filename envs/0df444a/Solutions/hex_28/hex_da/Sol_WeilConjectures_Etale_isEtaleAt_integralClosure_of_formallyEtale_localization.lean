-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_integralClosure_of_formallyEtale_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:11.262907+00:00
-- url     : https://prove2.me/submissions/d54e7730-92c4-47dc-a808-f1d8871984d6

import Mathlib
import Theorems.hex_d9.hex_2d.Thm_WeilConjectures_Etale_isLocalization_integralClosure_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_integralClosure_of_formallyEtale_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- Étaleness of an integral closure from its localization -/
theorem _root_.solution {R Y Rₘ Yₘ : Type} [CommRing R]
    [CommRing Y] [Algebra R Y] (M : Submonoid R) [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ]
    [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ] [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ]
    [IsScalarTower R Rₘ Yₘ] [IsLocalization (Algebra.algebraMapSubmonoid Y M) Yₘ]
    (het : Algebra.FormallyEtale Rₘ (integralClosure Rₘ Yₘ))
    (Q : Ideal (integralClosure R Y)) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure R Y))
      (Algebra.algebraMapSubmonoid (integralClosure R Y) M)) :
    Algebra.IsEtaleAt R Q := by
  letI : Algebra (integralClosure R Y) (integralClosure Rₘ Yₘ) :=
    (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ)).toAlgebra
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R Y) M)
      (integralClosure Rₘ Yₘ) :=
    isLocalization_integralClosure_localization (Rₘ := Rₘ) (Yₘ := Yₘ) M
  have hQp : Q.IsPrime := ‹_›
  let Q' : Ideal (integralClosure Rₘ Yₘ) :=
    Q.map (algebraMap (integralClosure R Y) (integralClosure Rₘ Yₘ))
  haveI hQ' : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ (integralClosure Rₘ Yₘ) Q hQp hQ.symm
  have hcomap : Q'.comap (algebraMap (integralClosure R Y) (integralClosure Rₘ Yₘ)) = Q :=
    IsLocalization.comap_map_of_isPrime_disjoint _ (integralClosure Rₘ Yₘ) hQp hQ.symm
  haveI hloc' : IsLocalization.AtPrime (Localization.AtPrime Q')
      (Q'.comap (algebraMap (integralClosure R Y) (integralClosure Rₘ Yₘ))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid (integralClosure R Y) M) (Localization.AtPrime Q') Q'
  have hM : (Q'.comap (algebraMap (integralClosure R Y) (integralClosure Rₘ Yₘ))).primeCompl =
      Q.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hcomap]
  haveI : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    unfold IsLocalization.AtPrime
    rw [← hM]
    exact hloc'

  haveI : Algebra.FormallyEtale R Rₘ := Algebra.FormallyEtale.of_isLocalization M
  haveI := het
  haveI : Algebra.FormallyEtale R (integralClosure Rₘ Yₘ) :=
    Algebra.FormallyEtale.comp R Rₘ (integralClosure Rₘ Yₘ)
  haveI : Algebra.FormallyEtale (integralClosure Rₘ Yₘ) (Localization.AtPrime Q') :=
    Algebra.FormallyEtale.of_isLocalization Q'.primeCompl
  haveI : Algebra.FormallyEtale R (Localization.AtPrime Q') :=
    Algebra.FormallyEtale.comp R (integralClosure Rₘ Yₘ) _
  haveI : IsScalarTower R (integralClosure R Y) (integralClosure Rₘ Yₘ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext (by
      change algebraMap R Yₘ r = algebraMap Y Yₘ (algebraMap R Y r)
      exact IsScalarTower.algebraMap_apply R Y Yₘ r)
  let e : Localization.AtPrime Q' ≃ₐ[integralClosure R Y] Localization.AtPrime Q :=
    IsLocalization.algEquiv Q.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R)

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_away_and_isEtaleAt_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:58.71043+00:00
-- url     : https://prove2.me/submissions/0ea08ba8-d248-498f-9351-dda9e505da5d

import Mathlib
import Theorems.hex_dd.hex_0c.Thm_WeilConjectures_Etale_isLocalization_integralClosure_of_isIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_away_and_isEtaleAt_integralClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- An integral formally étale algebra over $R[1/f]$ extends its integral closure -/
theorem _root_.solution
    {R Rf D : Type*} [CommRing R] [CommRing Rf] [CommRing D] (f : R)
    [Algebra R Rf] [IsLocalization.Away f Rf] [Algebra R D] [Algebra Rf D] [IsScalarTower R Rf D]
    [Algebra.IsIntegral Rf D] [Algebra.FormallyEtale Rf D] :
    IsLocalization.Away (algebraMap R (integralClosure R D) f) D ∧
      ∀ (Q : Ideal (integralClosure R D)) [Q.IsPrime],
        algebraMap R (integralClosure R D) f ∉ Q → Algebra.IsEtaleAt R Q := by
  have hloc := isLocalization_integralClosure_of_isIntegral (R := R) (Rₘ := Rf) (D := D)
    (Submonoid.powers f)
  have hsub : Algebra.algebraMapSubmonoid (integralClosure R D) (Submonoid.powers f) =
      Submonoid.powers (algebraMap R (integralClosure R D) f) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  have hA : IsLocalization.Away (algebraMap R (integralClosure R D) f) D := by
    rw [IsLocalization.Away, ← hsub]; exact hloc
  refine ⟨hA, fun Q _ hQ => ?_⟩
  have : Algebra.FormallyEtale R Rf := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  have hRD : Algebra.FormallyEtale R D := Algebra.FormallyEtale.comp R Rf D
  let e : Localization.Away (algebraMap R (integralClosure R D) f) ≃ₐ[integralClosure R D] D :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap R (integralClosure R D) f)) _ D
  have hE : Algebra.FormallyEtale R (Localization.Away (algebraMap R (integralClosure R D) f)) :=
    Algebra.FormallyEtale.of_equiv (e.symm.restrictScalars R)
  have hsubset := (Algebra.basicOpen_subset_etaleLocus_iff (R := R)).2 hE
  exact hsubset (show (⟨Q, inferInstance⟩ : PrimeSpectrum (integralClosure R D)) ∈
    PrimeSpectrum.basicOpen (algebraMap R (integralClosure R D) f) from hQ)

end WeilConjectures.Etale

end

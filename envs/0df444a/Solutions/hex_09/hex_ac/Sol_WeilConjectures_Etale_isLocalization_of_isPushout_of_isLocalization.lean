-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_of_isPushout_of_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:57.056186+00:00
-- url     : https://prove2.me/submissions/9517b4c1-2f16-41e4-8de6-f338c37ccf3d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_of_isPushout_of_isLocalization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Localization of a pushout -/
theorem _root_.solution
    {C A C₁ O₁ E L E₁ P : Type*} [CommRing C] [CommRing A] [CommRing C₁] [CommRing O₁]
    [CommRing E] [CommRing L] [CommRing E₁] [CommRing P]
    (S : Submonoid C) [Algebra C A] [IsLocalization S A]
    [Algebra C C₁] [Algebra C O₁] [Algebra C₁ O₁] [Algebra A O₁] [IsScalarTower C C₁ O₁]
    [IsScalarTower C A O₁] [IsLocalization (Algebra.algebraMapSubmonoid C₁ S) O₁]
    [Algebra C E] [Algebra C L] [Algebra E L] [Algebra A L] [IsScalarTower C E L]
    [IsScalarTower C A L] [IsLocalization (Algebra.algebraMapSubmonoid E S) L]
    [Algebra C E₁] [Algebra C₁ E₁] [Algebra E E₁] [IsScalarTower C C₁ E₁] [IsScalarTower C E E₁]
    [Algebra.IsPushout C C₁ E E₁]
    [Algebra C P] [Algebra A P] [Algebra L P] [Algebra O₁ P] [Algebra C₁ P] [Algebra E P]
    [Algebra E₁ P]
    [IsScalarTower C E₁ P] [IsScalarTower E E₁ P] [IsScalarTower E L P] [IsScalarTower C A P]
    [IsScalarTower C L P] [IsScalarTower A L P] [IsScalarTower C C₁ P] [IsScalarTower C₁ E₁ P]
    [IsScalarTower A O₁ P] [IsScalarTower C O₁ P] [IsScalarTower C₁ O₁ P]
    [Algebra.IsPushout A L O₁ P] :
    IsLocalization (Algebra.algebraMapSubmonoid E₁ S) P := by
  have hO : Algebra.IsPushout C C₁ A O₁ :=
    (Algebra.isLocalization_iff_isPushout S A (T := C₁) (B := O₁)).1 inferInstance
  have hL : Algebra.IsPushout C E A L :=
    (Algebra.isLocalization_iff_isPushout S A (T := E) (B := L)).1 inferInstance
  have h3 : Algebra.IsPushout C L C₁ P := by
    have : Algebra.IsPushout C A C₁ O₁ := hO.symm
    exact (Algebra.IsPushout.comp_iff C A C₁ (T := L) (S' := O₁) (T' := P)).2 inferInstance
  have h2 : Algebra.IsPushout E L E₁ P := by
    have : Algebra.IsPushout C E C₁ E₁ := (inferInstance : Algebra.IsPushout C C₁ E E₁).symm
    exact (Algebra.IsPushout.comp_iff C E C₁ (T := L) (S' := E₁) (T' := P)).1 h3
  have h1 : Algebra.IsPushout C E₁ A P := by
    have : Algebra.IsPushout C E A L := hL
    exact (Algebra.IsPushout.comp_iff C E A (T := E₁) (S' := L) (T' := P)).2 h2.symm
  exact (Algebra.isLocalization_iff_isPushout S A (T := E₁) (B := P)).2 h1

end WeilConjectures.Etale

end

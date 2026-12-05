-- Prove2me | Definitions.hex_d5.hex_02.Def_WeilConjectures_TraceFormula_FinitenessNormalGamma
-- name    : WeilConjectures_TraceFormula_FinitenessNormalGamma
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:57.548613+00:00
-- url     : https://prove2.me/theorems/d502905c-55da-52d6-9a88-27f2f0fd8f8e
-- title:
--   Étaleness at a prime from étaleness of the localization
-- statement:
--   If $C_P$ (localized over $p$) is formally étale over $R_p$, then $C$ is étale over $R$ at every prime $P$ over $p$ (`isEtaleAt_of_isLocalization`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessFiniteSep
import Definitions.hex_21.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalStein

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étaleness at a prime from étaleness of the localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

theorem isEtaleAt_of_isLocalization {R C A K : Type u} [CommRing R] [CommRing C] [CommRing A]
    [CommRing K] [Algebra R C] [Algebra C A] [Algebra R A] [IsScalarTower R C A]
    [Algebra R K] [Algebra K A] [IsScalarTower R K A] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime K p] [IsLocalization (Algebra.algebraMapSubmonoid C p.primeCompl) A]
    [Algebra.FormallyEtale K A] (P : Ideal C) [P.IsPrime]
    (hP : P.comap (algebraMap R C) = p) : Algebra.IsEtaleAt R P := by
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  have : Algebra.FormallyEtale R A := Algebra.FormallyEtale.comp R K A
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid C p.primeCompl : Set C) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrP
    apply hr
    rw [← hP]
    exact hrP
  have hle : Algebra.algebraMapSubmonoid C p.primeCompl ≤ P.primeCompl := fun x hx hxP ↦
    Set.disjoint_left.mp hdisj hx hxP
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe A (Localization.AtPrime P) _ _ hle
  have : IsScalarTower C A (Localization.AtPrime P) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A (Localization.AtPrime P) _ _ hle
  have : IsLocalization (P.primeCompl.map (algebraMap C A)) (Localization.AtPrime P) :=
    IsLocalization.isLocalization_of_submonoid_le A (Localization.AtPrime P) _ _ hle
  have : Algebra.FormallyEtale A (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization (P.primeCompl.map (algebraMap C A))
  have : IsScalarTower R A (Localization.AtPrime P) := by
    refine IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := Localization.AtPrime P) ?_
    rw [IsScalarTower.algebraMap_eq R C A, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq C A (Localization.AtPrime P),
      ← IsScalarTower.algebraMap_eq R C (Localization.AtPrime P)]
  exact Algebra.FormallyEtale.comp R A _

end WeilConjectures.TraceFormula.Finiteness



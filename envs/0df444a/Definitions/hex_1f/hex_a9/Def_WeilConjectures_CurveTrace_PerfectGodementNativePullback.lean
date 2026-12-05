-- Prove2me | Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
-- name    : WeilConjectures_CurveTrace_PerfectGodementNativePullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:40.6983+00:00
-- url     : https://prove2.me/theorems/1fa9b56b-f929-5f6d-a54c-214912034a5a
-- title:
--   Derived global sections under pullback along an isomorphism
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `pulledSectionsFunctor f` $=\Gamma(X,f^{*}-)$; `derivedSectionsPullback f`: the induced map $R\Gamma(Y,-)\to R\Gamma(X,f^{*}-)$, an isomorphism (instance).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_89.hex_38.Def_WeilConjectures_CurveTrace_DerivedNaturalIso
import Definitions.hex_58.hex_72.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections under pullback along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- Global sections of the pullback along an isomorphism. -/
abbrev pulledSectionsFunctor := smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor (X := X)

/-- The map of derived global sections induced by an isomorphism. -/
def derivedSectionsPullback : CompactSupportModel.sectionsFunctor.rightDerivedFunctorPlus ⟶
    (pulledSectionsFunctor f).rightDerivedFunctorPlus :=
  DerivedResolution.rightDerivedPlusMap (sectionsPullback f)

/-- The induced map of derived global sections is an isomorphism. Registered as an instance. -/
instance derivedSectionsPullback_isIso : IsIso (derivedSectionsPullback f) :=
  DerivedResolution.rightDerivedPlusMap_isIso (sectionsPullback f)

variable (F : SmallEtaleAbelianSheaf Y)

local instance nativeNormalizedSectionsUnit :
    IsIso (CompactSupportModel.sectionsFunctor.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf Y)).obj (Normalized.plus Y F))) :=
  isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (integralSheaf Y) (Normalized.plus Y F) 0
    (Normalized.extended_acyclic Y F)

local instance nativeNormalizedPulledSectionsUnit :
    IsIso ((pulledSectionsFunctor f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf Y)).obj (Normalized.plus Y F))) :=
  DerivedResolution.rightDerivedPlusUnit_isIso_of_natIso (sectionsPullback f) _

end WeilConjectures.CurveTrace.Godement



-- Prove2me | Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
-- name    : WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:40:11.061877+00:00
-- url     : https://prove2.me/theorems/d642e3ff-9a08-5169-bff5-e0aeff796ba3
-- title:
--   Injective resolutions under pullback along an isomorphism
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `injectivePullbackCoefficientMap`: $f^{*}$ of the injective resolution of $A$ maps to that of $f^{*}A$; `injectiveSectionsPullback`, `injectiveHomPullback`: the induced maps of global sections and of global complexes.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_96.hex_3a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injective resolutions under pullback along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

/-- The map from the pulled-back injective resolution to that of the pullback. -/
def injectivePullbackCoefficientMap :
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CompactSupportModel.resolution A).cochainComplex ⟶
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex :=
  (exactMappedInjectiveResolutionCochainIso (smallEtalePullback f) (CompactSupportModel.resolution A)).inv ≫
    injectiveCoefficientMap
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A))
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)) (𝟙 _)

/-- The induced map on global sections of injective resolutions. -/
def injectiveSectionsPullback :
    ((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CompactSupportModel.resolution A).cochainComplex ⟶
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex :=
  (NatTrans.mapHomologicalComplex (sectionsPullback f) (ComplexShape.up ℤ)).app
      (CompactSupportModel.resolution A).cochainComplex ≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor))
      (ComplexShape.up ℤ)).app (CompactSupportModel.resolution A).cochainComplex).inv ≫
    (CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (injectivePullbackCoefficientMap f A)

/-- The induced map of global complexes. -/
def injectiveHomPullback : CompactSupportModel.globalComplex A ⟶
    CompactSupportModel.globalComplex ((smallEtalePullback f).obj A) :=
  (CompactSupportModel.homSingleIso (integralSheaf Y) (CompactSupportModel.resolution A).cochainComplex).hom ≫
    injectiveSectionsPullback f A ≫
    (CompactSupportModel.homSingleIso (integralSheaf X)
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex).inv

theorem injectivePullbackOnPulledResolution_factor :
    injectivePullbackOnPulledResolution f A =
      (mapExtendIso (smallEtalePullback f) (Normalized.complex Y A)).inv ≫
        ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison Y A) ≫ injectivePullbackCoefficientMap f A := rfl

end WeilConjectures.CurveTrace.Godement



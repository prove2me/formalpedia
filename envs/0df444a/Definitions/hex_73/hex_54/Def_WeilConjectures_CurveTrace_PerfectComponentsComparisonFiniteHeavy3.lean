-- Prove2me | Definitions.hex_73.hex_54.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy3
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:39:38.157268+00:00
-- url     : https://prove2.me/theorems/7354c63f-0081-574a-a5c2-f396d782e753
-- title:
--   Derived global sections of a finite pushforward
-- statement:
--   For $f$ finite: `finitePushResolutionIso`, `finitePushNativeIso`: $R\Gamma(X,f_*F)\cong R\Gamma(Y,F)$, through the pushed-forward Godement resolution. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
import Definitions.hex_29.hex_9b.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy2

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections of a finite pushforward -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- Derived global sections of a finite pushforward through the pushed resolution. -/
def finitePushResolutionIso (F : SmallEtaleAbelianSheaf Y) :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus ((smallEtalePushforward f).obj F)))) ≅
      DerivedCategory.Q.obj
        (((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (pushedResolution f F).obj) :=
  DerivedCategory.Plus.ι.mapIso
    (DerivedResolution.viaResolutionPlusIso (pushedResolution f F) (pushedAugmentation f F)
      (CompactSupportModel.sectionsFunctor (X := X))) ≪≫
    (DerivedCategory.quotientCompQhIso Ab.{1}).app _

/-- Derived global sections of a finite pushforward as derived global sections upstairs. -/
def finitePushNativeIso (F : SmallEtaleAbelianSheaf Y) :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus ((smallEtalePushforward f).obj F)))) ≅
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus F))) :=
  finitePushResolutionIso f F ≪≫
    DerivedCategory.Q.mapIso ((CochainComplex.Plus.ι Ab.{1}).mapIso
      (pushedSectionsIso f (Godement.Normalized.plus Y F))) ≪≫
      (Godement.Normalized.derivedGlobalSectionsIso Y F).symm

end WeilConjectures.CurveTrace.ParallelComponents.Comparison



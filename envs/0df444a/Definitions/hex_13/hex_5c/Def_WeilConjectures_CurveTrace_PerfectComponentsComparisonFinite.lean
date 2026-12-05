-- Prove2me | Definitions.hex_13.hex_5c.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:16.077644+00:00
-- url     : https://prove2.me/theorems/135cbd9c-9a1e-58fe-a3ff-bfd81a71cd02
-- title:
--   Godement resolutions pushed forward along a finite map
-- statement:
--   For $f:Y\to X$ finite: `pushedResolution f F`: $f_*$ of the Godement resolution of $F$; `pushSingleIso`, `pushedAugmentation`: its augmentation from $f_*F$; `pushedSectionsIso`: global sections on $X$ of $f_*C$ are global sections on $Y$ of $C$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_79.Def_WeilConjectures_CurveTrace_PerfectAcyclicStrictCoefficient
import Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Godement resolutions pushed forward along a finite map -/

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

/-- The pushforward of the Godement resolution along a finite map. -/
abbrev pushedResolution (F : SmallEtaleAbelianSheaf Y) :=
  (smallEtalePushforward f).mapCochainComplexPlus.obj (Godement.Normalized.plus Y F)

/-- The pushforward of a single complex. -/
def pushSingleIso (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward f).mapCochainComplexPlus.obj (DerivedResolution.singlePlus F) ≅
      DerivedResolution.singlePlus ((smallEtalePushforward f).obj F) :=
  ObjectProperty.isoMk _ (((smallEtalePushforward f).mapCochainComplexSingleFunctor 0).app F)

/-- The augmentation of the pushed-forward resolution. -/
def pushedAugmentation (F : SmallEtaleAbelianSheaf Y) :
    DerivedResolution.singlePlus ((smallEtalePushforward f).obj F) ⟶ pushedResolution f F :=
  (pushSingleIso f F).inv ≫
    (smallEtalePushforward f).mapCochainComplexPlus.map (Godement.Normalized.augmentationPlus Y F)

/-- Global sections of a pushforward as global sections upstairs. -/
def pushedSectionsIso (C : CochainComplex.Plus (SmallEtaleAbelianSheaf Y)) :
    (CompactSupportModel.sectionsFunctor (X := X)).mapCochainComplexPlus.obj
        ((smallEtalePushforward f).mapCochainComplexPlus.obj C) ≅
      (CompactSupportModel.sectionsFunctor (X := Y)).mapCochainComplexPlus.obj C :=
  ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents
    (fun q => (pushforwardGlobalSectionsIso f (C.obj.X q)).symm)
    (by
      intro q r _
      change (pushforwardGlobalSectionsIso f (C.obj.X q)).inv ≫
        (CompactSupportModel.sectionsFunctor (X := Y)).map (C.obj.d q r) =
          (CompactSupportModel.sectionsFunctor (X := X)).map
            ((smallEtalePushforward f).map (C.obj.d q r)) ≫
              (pushforwardGlobalSectionsIso f (C.obj.X r)).inv
      exact (Iso.inv_comp_eq (pushforwardGlobalSectionsIso f (C.obj.X q))).2 (by
        rw [← Category.assoc, ← pushforwardGlobalSectionsIso_naturality]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])))

end WeilConjectures.CurveTrace.ParallelComponents.Comparison



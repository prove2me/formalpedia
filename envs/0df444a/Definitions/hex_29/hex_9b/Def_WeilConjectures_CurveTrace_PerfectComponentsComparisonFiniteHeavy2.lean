-- Prove2me | Definitions.hex_29.hex_9b.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:51.466144+00:00
-- url     : https://prove2.me/theorems/299bb91a-3601-5996-9e63-108c0ee149fb
-- title:
--   The pushed-forward Godement resolution resolves $f_*F$
-- statement:
--   For $f$ finite, the augmentation $f_*F\to f_*$(Godement resolution) is a quasi-isomorphism (instance `pushedAugmentation_quasiIso`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_13.hex_5c.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pushed-forward Godement resolution resolves $f_*F$ -/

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

/-- The pushed-forward augmentation is a quasi-isomorphism. Registered as an instance. -/
instance pushedAugmentation_quasiIso (F : SmallEtaleAbelianSheaf Y) :
    QuasiIso (pushedAugmentation f F).hom := by
  change QuasiIso ((pushSingleIso f F).inv.hom ≫
    ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Godement.Normalized.augmentationPlus Y F).hom)
  infer_instance

end WeilConjectures.CurveTrace.ParallelComponents.Comparison



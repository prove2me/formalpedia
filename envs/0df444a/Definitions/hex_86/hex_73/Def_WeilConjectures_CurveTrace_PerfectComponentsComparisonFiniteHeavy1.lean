-- Prove2me | Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:02.091804+00:00
-- url     : https://prove2.me/theorems/867328a8-afb1-52ae-8da0-5f981be48caf
-- title:
--   Finite pushforward preserves acyclic sheaves
-- statement:
--   For $f$ finite, $f_*$ of a sheaf acyclic for global sections is acyclic (`finitePush_extAcyclic`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_13.hex_5c.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite pushforward preserves acyclic sheaves -/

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

theorem finitePush_extAcyclic (F : SmallEtaleAbelianSheaf Y)
    (hF : IsExtAcyclic (Godement.integralSheaf Y) F) :
    IsExtAcyclic (Godement.integralSheaf X) ((smallEtalePushforward f).obj F) := by
  intro q
  have := hF q
  exact (HFiniteEquiv f F (q + 1)).toEquiv.subsingleton

local instance pushedResolutionUnit (F : SmallEtaleAbelianSheaf Y) :
    IsIso ((CompactSupportModel.sectionsFunctor (X := X)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf X)).obj (pushedResolution f F))) := by
  have : (pushedResolution f F).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE
      (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (Godement.Normalized.extended Y F)) 0
    infer_instance
  exact isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (Godement.integralSheaf X)
    (pushedResolution f F) 0
    (fun q => finitePush_extAcyclic f _ (Godement.Normalized.extended_acyclic Y F q))

end WeilConjectures.CurveTrace.ParallelComponents.Comparison



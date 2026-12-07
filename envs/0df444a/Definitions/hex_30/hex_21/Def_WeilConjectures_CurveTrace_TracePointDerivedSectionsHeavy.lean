-- Prove2me | Definitions.hex_30.hex_21.Def_WeilConjectures_CurveTrace_TracePointDerivedSectionsHeavy
-- name    : WeilConjectures_CurveTrace_TracePointDerivedSectionsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:09:56.653691+00:00
-- url     : https://prove2.me/theorems/30216d69-0faa-593f-90f4-2e0e5b5f3fab
-- title:
--   Derived sections over a finite scheme over a separably closed field
-- statement:
--   For $g:Y\to\operatorname{Spec}\Omega$ finite with $\Omega$ separably closed, every bounded-below complex of sheaves of $\mathbb Z/n$-modules computes derived global sections, and `pointSectionsIso` identifies them with its complex of global sections. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_50.Def_WeilConjectures_CurveTrace_PerfectFinitePointDerivedHeavy
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointSmallEtale_fiber_additive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived sections over a finite scheme over a separably closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Point

variable (n : ℕ) {Y : Scheme.{0}}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem pointSections_unit_isIso {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : Y ⟶ Spec (.of Ω))
    [IsFinite g] (K : CochainComplex.Plus (Sheaves Y n)) :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K)) := by
  obtain ⟨a, ha⟩ := K.property
  let := ha
  exact nativeSections_unit_isIso_of_underlying_acyclic Y n K a
    (fun q ↦ finitePoint_extAcyclic g _)

/-- Derived sections over a finite scheme over a separably closed field. -/
def pointSectionsIso {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : Y ⟶ Spec (.of Ω)) [IsFinite g]
    (K : CochainComplex.Plus (Sheaves Y n)) :
    DerivedCategory.Plus.ι.obj ((nativeDerivedGlobalSections Y n).obj
      (DerivedCategory.Plus.Q.obj K)) ≅
      DerivedCategory.Q.obj ((nativeSections Y n).mapCochainComplexPlus.obj K).obj :=
  letI := pointSections_unit_isIso n g K
  DerivedCategory.Plus.ι.mapIso (acyclicVia n (Iso.refl (DerivedCategory.Plus.Q.obj K)) ≪≫
      DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso (nativeSections Y n) K)) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app
      ((nativeSections Y n).mapCochainComplexPlus.obj K).obj

end Point

end WeilConjectures.CurveTrace.Trace



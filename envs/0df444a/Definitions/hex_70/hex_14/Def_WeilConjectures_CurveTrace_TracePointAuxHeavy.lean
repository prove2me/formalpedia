-- Prove2me | Definitions.hex_70.hex_14.Def_WeilConjectures_CurveTrace_TracePointAuxHeavy
-- name    : WeilConjectures_CurveTrace_TracePointAuxHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:14:43.201943+00:00
-- url     : https://prove2.me/theorems/70140126-afd4-5cfa-b73e-7aefb75300f6
-- title:
--   Compactly supported cohomology over a finite base
-- statement:
--   `pointCompactSectionsIso`: for $c$ finite, every bounded-below complex computes derived sections, and compactly supported cohomology of the class of $P$ is the complex of global sections of its extension. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_30.hex_21.Def_WeilConjectures_CurveTrace_TracePointDerivedSectionsHeavy
import Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology over a finite base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Frobenius

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

local instance pointSectionsUnitIsIsoFrob (K : CochainComplex.Plus (Sheaves (geom c) n)) :
    IsIso ((nativeSections (geom c) n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K)) :=
  haveI : IsFinite (geomToSpec c) := inferInstance
  pointSections_unit_isIso n (geomToSpec c) K

/-- Compactly supported cohomology over a finite base as global sections. -/
def pointCompactSectionsIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    compactSections n c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≅
      DerivedCategory.Q.obj ((nativeSections (geom c) n).mapCochainComplexPlus.obj
        (shriekPullPlus n c j P m)).obj :=
  haveI : IsFinite (geomToSpec c) := inferInstance
  haveI := pointSections_unit_isIso n (geomToSpec c) (shriekPullPlus n c j P m)
  DerivedCategory.Plus.ι.mapIso (acyclicVia n (shriekPullResolutionIso n c j P m) ≪≫
      DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso (nativeSections (geom c) n)
        (shriekPullPlus n c j P m))) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app
      ((nativeSections (geom c) n).mapCochainComplexPlus.obj (shriekPullPlus n c j P m)).obj

end Frobenius

section FrobeniusPow

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end FrobeniusPow

end WeilConjectures.CurveTrace.Trace



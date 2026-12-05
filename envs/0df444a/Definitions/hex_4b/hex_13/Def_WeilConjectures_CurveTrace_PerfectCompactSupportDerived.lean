-- Prove2me | Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
-- name    : WeilConjectures_CurveTrace_PerfectCompactSupportDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:21.160148+00:00
-- url     : https://prove2.me/theorems/4b13b98a-3a1b-5ac4-8134-362fc8179086
-- title:
--   Derived global sections and the compact support object
-- statement:
--   `sectionsFunctor`: global sections as $\operatorname{Hom}(\mathbb Z,-)$; `derivedGlobalSections`: its right derived functor on $D^+$; `derivedObject i F`: $R\Gamma(X,j_!j^{*}F)$ for the complement $j$ of a closed $i:Z\to X$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections and the compact support object -/

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactSupportModel

variable {X Z : Scheme.{0}}

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- Global sections as maps from the constant sheaf `ℤ`. -/
abbrev sectionsFunctor : SmallEtaleAbelianSheaf X ⥤ Ab.{1} :=
  preadditiveCoyoneda.obj (op
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- The right derived functor of global sections on bounded-below derived categories. -/
def derivedGlobalSections : DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤
    DerivedCategory.Plus Ab.{1} := sectionsFunctor.rightDerivedFunctorPlus

variable (i : Z ⟶ X) [IsClosedImmersion i]

/-- Derived global sections of the compactly supported sheaf. -/
def derivedObject (F : SmallEtaleAbelianSheaf X) : DerivedCategory.Plus Ab.{1} :=
  derivedGlobalSections.obj (DerivedCategory.Plus.Q.obj
    (DerivedResolution.singlePlus (supportSheaf i F)))

end WeilConjectures.CurveTrace.CompactSupportModel



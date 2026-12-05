-- Prove2me | Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:37.327926+00:00
-- url     : https://prove2.me/theorems/5d298220-b949-5670-b7d8-d4d22c955dc0
-- title:
--   The derived functor of an exact functor on a bounded below complex
-- statement:
--   For an exact functor $F$, its derived functor on the bounded below derived category, evaluated on a bounded below complex $P$, is isomorphic to the class of $F(P)$ (`exactDerivedPlusOnComplexIso`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The derived functor of an exact functor on a bounded below complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} {D : Type u₂}
  [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def exactDerivedPlusOnComplexIso (P : CochainComplex.Plus C) :
    (exactDerivedPlusFunctor F).obj (DerivedCategory.Plus.Q.obj P) ≅
      DerivedCategory.Plus.Q.obj ((F.mapCochainComplexPlus).obj P) :=
  DerivedCategory.Plus.ι.preimageIso
    ((exactDerivedPlusFactors F).app (DerivedCategory.Plus.Q.obj P) ≪≫
      F.mapDerivedCategory.mapIso ((DerivedCategory.quotientCompQhIso C).app P.obj) ≪≫
      F.mapDerivedCategoryFactors.app P.obj ≪≫
      ((DerivedCategory.quotientCompQhIso D).app
        ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)).symm)

end WeilConjectures.CurveTrace.CoefficientComplex



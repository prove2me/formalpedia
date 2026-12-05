-- Prove2me | Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
-- name    : WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:55.296712+00:00
-- url     : https://prove2.me/theorems/b86f17c9-c569-5d55-9aea-c25838bfba9b
-- title:
--   Exact functors commute with homology
-- statement:
--   Here `pullPlus F` is the functor induced on bounded-below derived categories by an exact functor $F$. `exactPlusHomologyNatIso i`: $H^i\circ$ `pullPlus F` $\cong F\circ H^i$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors commute with homology -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact functors commute with homology of complexes. -/
private def cochainHomologyNatIso (i : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) i ≅
      HomologicalComplex.homologyFunctor A (.up ℤ) i ⋙ F := by
  let S := HomologicalComplex.shortComplexFunctor A (.up ℤ) i
  let T := HomologicalComplex.shortComplexFunctor B (.up ℤ) i
  let H := ShortComplex.homologyFunctor B
  let a : F.mapHomologicalComplex (.up ℤ) ⋙ T ≅ S ⋙ F.mapShortComplex := Iso.refl _
  exact Functor.isoWhiskerLeft _ (HomologicalComplex.homologyFunctorIso B (.up ℤ) i) ≪≫
    (Functor.associator _ T H).symm ≪≫ Functor.isoWhiskerRight a H ≪≫
    Functor.associator S _ H ≪≫ Functor.isoWhiskerLeft S (ShortComplex.homologyFunctorIso F) ≪≫
    (Functor.associator S _ F).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorIso A (.up ℤ) i).symm F

variable [HasDerivedCategory A] [HasDerivedCategory B]

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact functors commute with homology in the derived category. -/
private def derivedHomologyNatIso (i : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B i ≅
      DerivedCategory.homologyFunctor A i ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (.up ℤ)) B).preimageIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors B i) ≪≫
        cochainHomologyNatIso F i ≪≫
        Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A i).symm F ≪≫
        Functor.associator _ _ _)

set_option backward.isDefEq.respectTransparency.types false in

/-- `H^i ∘ pullPlus F ≅ F ∘ H^i` for exact `F`. -/
def exactPlusHomologyNatIso (i : ℤ) :
    pullPlus F ⋙ DerivedCategory.Plus.homologyFunctor B i ≅
      DerivedCategory.Plus.homologyFunctor A i ⋙ F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullPlusιIso F) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedHomologyNatIso F i) ≪≫
    (Functor.associator _ _ _).symm

end WeilConjectures.PoincareDuality.TraceFK



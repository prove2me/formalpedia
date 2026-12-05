-- Prove2me | Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:27.737866+00:00
-- url     : https://prove2.me/theorems/e650d567-13c1-5a3b-b670-39d7c0ca3173
-- title:
--   Derived functors on an injective resolution
-- statement:
--   `derivedPushResolutionIso R`: $RF(G[0])\cong F(R)$ for an injective resolution $R$, natural in maps of resolutions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_48.Def_WeilConjectures_CurveTrace_PerfectAcyclicComplexComparison
import Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functors on an injective resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open WeilConjectures.CurveTrace.DerivedResolution (acyclicComplexIso acyclicComplexIso_naturality)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

/-- The unit of the derived functor on an injective resolution is an isomorphism. -/
private instance isIso_resolutionUnit {G : A} (R : InjectiveResolution G) :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) := by
  letI (n : ℤ) : Injective ((resolutionPlus R).obj.X n) :=
    inferInstanceAs (Injective (R.cochainComplex.X n))
  infer_instance

/-- `RF(G[0]) ≅ F(R)` for an injective resolution `R` of `G`. -/
def derivedPushResolutionIso {G : A} (R : InjectiveResolution G) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj G) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj (resolutionPlus R)) :=
  F.rightDerivedFunctorPlus.mapIso (asIso (toResolutionPlus R)) ≪≫
    acyclicComplexIso F (resolutionPlus R)

set_option backward.isDefEq.respectTransparency.types false in
lemma derivedPushResolutionIso_naturality {G G' : A} {α : G ⟶ G'}
    {R : InjectiveResolution G} {R' : InjectiveResolution G'}
    (φ : InjectiveResolution.Hom R R' α) :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map α) ≫
        (derivedPushResolutionIso F R').hom =
      (derivedPushResolutionIso F R).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (resolutionPlusMap R R' φ)) := by
  let D := F.rightDerivedFunctorPlus
  let q : CochainComplex.Plus A ⥤ DerivedCategory.Plus A := DerivedCategory.Plus.Q
  let r := resolutionPlusMap R R' φ
  let a := (acyclicComplexIso F (resolutionPlus R)).hom
  let a' := (acyclicComplexIso F (resolutionPlus R')).hom
  have h := congrArg (fun k ↦ D.map k) (toResolutionPlus_naturality R R' φ)
  simp only [Functor.map_comp] at h
  have ha : D.map (q.map r) ≫ a' =
      a ≫ DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map r) :=
    acyclicComplexIso_naturality F r
  change D.map ((DerivedCategory.Plus.singleFunctor A 0).map α) ≫
      (D.map (toResolutionPlus R') ≫ a') =
    (D.map (toResolutionPlus R) ≫ a) ≫
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map r)
  rw [← Category.assoc, h, Category.assoc, ha, ← Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK



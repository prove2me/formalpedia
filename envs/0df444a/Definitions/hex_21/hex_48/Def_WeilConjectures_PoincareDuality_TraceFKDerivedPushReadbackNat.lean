-- Prove2me | Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:47.394538+00:00
-- url     : https://prove2.me/theorems/2148618d-21f7-539f-add2-68f085c36bca
-- title:
--   Reading derived functors on an injective resolution
-- statement:
--   `derivedPushReadbackIso R n`: $H^n(RF(G[0]))\cong H^n(F(R))$ for an injective resolution $R$ of $G$, natural in maps of resolutions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_66.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExtendPushNat
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reading derived functors on an injective resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open WeilConjectures.TraceFormula.Proj (plusQIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

/-- Homology of bounded-below complexes through the derived category. -/
private def cochainPlusHomologyNatIso (B : Type*) [Category* B] [Abelian B]
    [HasDerivedCategory B] (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor B n ≅
      CochainComplex.Plus.ι B ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) n := by
  let e : (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι) ≅
      (CochainComplex.Plus.ι B ⋙ DerivedCategory.Q) :=
    NatIso.ofComponents plusQIso (fun m ↦ (DerivedCategory.quotientCompQhIso B).hom.naturality m.hom)
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor B n) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors B n)

/-- Homology of the extension of an `ℕ`-indexed complex. -/
private def extendReadNatIso (B : Type*) [Category* B] [Abelian B] (n : ℕ) :
    ComplexShape.embeddingUpNat.extendFunctor B ⋙
      HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ) ≅
    HomologicalComplex.homologyFunctor B (.up ℕ) n :=
  NatIso.ofComponents (fun K ↦ K.extendHomologyIso ComplexShape.embeddingUpNat
    (j := n) (j' := (n : ℤ)) rfl) (fun m ↦
      HomologicalComplex.extendHomologyIso_hom_naturality m ComplexShape.embeddingUpNat rfl)

/-- Homology of the pushed-forward extended resolution. -/
private def pushHomologyExtendNatIso (n : ℕ) :
    ComplexShape.embeddingUpNat.extendFunctor A ⋙
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ)) ≅
    F.mapHomologicalComplex (.up ℕ) ⋙ HomologicalComplex.homologyFunctor B (.up ℕ) n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendPushNatIso F) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (extendReadNatIso B n)

/-- `Hⁿ(RF(G[0])) ≅ Hⁿ(F(R))` for an injective resolution `R` of `G`. -/
def derivedPushReadbackIso {G : A} (R : InjectiveResolution G) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj G)) ≅
    (((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).homology n) :=
  (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).mapIso (derivedPushResolutionIso F R) ≪≫
    (cochainPlusHomologyNatIso B (n : ℤ)).app (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≪≫
    (pushHomologyExtendNatIso F n).app R.cocomplex

set_option backward.isDefEq.respectTransparency.types false in
lemma derivedPushReadbackIso_naturality {G G' : A} {α : G ⟶ G'}
    {R : InjectiveResolution G} {R' : InjectiveResolution G'}
    (φ : InjectiveResolution.Hom R R' α) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0) ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map α ≫
      (derivedPushReadbackIso F R' n).hom =
    (derivedPushReadbackIso F R n).hom ≫ HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n := by
  let H := DerivedCategory.Plus.homologyFunctor B (n : ℤ)
  let q : CochainComplex.Plus B ⥤ DerivedCategory.Plus B := DerivedCategory.Plus.Q
  let D := F.rightDerivedFunctorPlus
  let m := (DerivedCategory.Plus.singleFunctor A 0).map α
  let l := F.mapCochainComplexPlus.map (resolutionPlusMap R R' φ)
  let a := (derivedPushResolutionIso F R).hom
  let a' := (derivedPushResolutionIso F R').hom
  let b := (cochainPlusHomologyNatIso B (n : ℤ)).hom
  let c := (pushHomologyExtendNatIso F n).hom
  have h₁ : H.map (D.map m) ≫ H.map a' = H.map a ≫ H.map (q.map l) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg H.map (derivedPushResolutionIso_naturality F φ)
  have h₂ := b.naturality l
  have h₃ :
      (CochainComplex.Plus.ι B ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ)).map l ≫
          c.app R'.cocomplex =
        c.app R.cocomplex ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n :=
    c.naturality φ.hom
  change H.map (D.map m) ≫ (H.map a' ≫ b.app _ ≫ c.app _) =
    (H.map a ≫ b.app _ ≫ c.app _) ≫ _
  rw [← Category.assoc (H.map (D.map m)), h₁]
  simp only [Category.assoc]
  erw [← Category.assoc (H.map (q.map l)), h₂, Category.assoc]
  exact congrArg (fun w ↦ H.map a ≫ b.app (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫ w) h₃

end WeilConjectures.PoincareDuality.TraceFK

noncomputable section
namespace WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Abelian DerivedCategory

/-- Homology through the derived category, for the readback. -/
abbrev cochainPlusHomologyNatIsoReadback
    (B : Type*) [Category* B] [Abelian B] [HasDerivedCategory B] (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor B n ≅
      CochainComplex.Plus.ι B ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) n :=
  cochainPlusHomologyNatIso B n

/-- Homology of the extension, for the readback. -/
abbrev extendReadNatIsoReadback
    (B : Type*) [Category* B] [Abelian B] (n : ℕ) :
    ComplexShape.embeddingUpNat.extendFunctor B ⋙
      HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ) ≅
    HomologicalComplex.homologyFunctor B (.up ℕ) n :=
  extendReadNatIso B n

/-- Homology of the pushed-forward extension, for the readback. -/
abbrev pushHomologyExtendNatIsoReadback
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (n : ℕ) :
    ComplexShape.embeddingUpNat.extendFunctor A ⋙
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ)) ≅
    F.mapHomologicalComplex (.up ℕ) ⋙ HomologicalComplex.homologyFunctor B (.up ℕ) n :=
  pushHomologyExtendNatIso F n

end WeilConjectures.PoincareDuality.TraceFK



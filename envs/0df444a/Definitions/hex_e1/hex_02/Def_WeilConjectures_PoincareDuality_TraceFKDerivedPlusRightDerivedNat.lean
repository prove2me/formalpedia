-- Prove2me | Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:37.046642+00:00
-- url     : https://prove2.me/theorems/e10251a5-c41e-560c-b9e7-fda7a5386218
-- title:
--   Two constructions of right derived functors agree
-- statement:
--   `rightDerivedPlusReadNatIso`: $H^n(RF(G[0]))\cong R^nF(G)$, between the derived-category and the classical right derived functors.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two constructions of right derived functors agree -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open WeilConjectures.CurveTrace (injectiveCoefficientHom)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (n : ℕ)

/-- `G ↦ Hⁿ(RF(G[0]))`. -/
private abbrev plusRead :=
  DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor B (n : ℤ)

/-- The comparison `Hⁿ(RF(G[0])) ≅ RⁿF(G)` at an object. -/
private def rightDerivedCompareApp (G : A) :
    (plusRead F n).obj G ≅ (F.rightDerived n).obj G :=
  derivedPushReadbackIso F (injectiveResolution G) n ≪≫
    ((injectiveResolution G).isoRightDerivedObj F n).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma rightDerivedCompare_naturality {G G' : A} (α : G ⟶ G') :
    (plusRead F n).map α ≫ (rightDerivedCompareApp F n G').hom =
      (rightDerivedCompareApp F n G).hom ≫ (F.rightDerived n).map α := by
  let R := injectiveResolution G
  let R' := injectiveResolution G'
  let φ := injectiveCoefficientHom R R' α
  let a := derivedPushReadbackIso F R n
  let a' := derivedPushReadbackIso F R' n
  let b := R.isoRightDerivedObj F n
  let b' := R'.isoRightDerivedObj F n
  let m := (plusRead F n).map α
  let r := (F.rightDerived n).map α
  let h := HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n
  have ha : m ≫ a'.hom = a.hom ≫ h := derivedPushReadbackIso_naturality F φ n
  have hb : b.inv ≫ r = h ≫ b'.inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality α R R' φ.hom
      (InjectiveResolution.desc_commutes_zero α R' R) F n
  change m ≫ (a'.hom ≫ b'.inv) = (a.hom ≫ b.inv) ≫ r
  calc
    _ = (m ≫ a'.hom) ≫ b'.inv := (Category.assoc _ _ _).symm
    _ = (a.hom ≫ h) ≫ b'.inv := congrArg (fun k ↦ k ≫ b'.inv) ha
    _ = a.hom ≫ (h ≫ b'.inv) := Category.assoc _ _ _
    _ = a.hom ≫ (b.inv ≫ r) := congrArg (fun k ↦ a.hom ≫ k) hb.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- `Hⁿ(RF(-[0])) ≅ RⁿF`. -/
def rightDerivedPlusReadNatIso : plusRead F n ≅ F.rightDerived n :=
  NatIso.ofComponents (rightDerivedCompareApp F n) (rightDerivedCompare_naturality F n)

end WeilConjectures.PoincareDuality.TraceFK



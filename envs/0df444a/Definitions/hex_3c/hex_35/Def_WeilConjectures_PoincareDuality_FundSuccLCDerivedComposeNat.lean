-- Prove2me | Definitions.hex_3c.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccLCDerivedComposeNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLCDerivedComposeNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:35.24056+00:00
-- url     : https://prove2.me/theorems/3c352b32-9b2b-52ba-99d5-1f221570191e
-- title:
--   The right derived functor of a composite, when the first functor preserves injectives
-- statement:
--   Let $F:\mathcal A\to\mathcal B$, $G:\mathcal B\to\mathcal C$ be additive functors between abelian categories with derived categories, $\mathcal A$ and $\mathcal B$ having enough injectives. `rightDerivedCompositionNatIsoOfUnits`: if the unit of $R^+G$ is invertible on the images under $F$ of bounded-below complexes of injectives, then $R^+(F\circ G)\cong R^+F\circ R^+G$ on $D^+(\mathcal A)$; `rightDerivedCompositionNatIso`: the case where $F$ preserves injective objects. The isomorphism is compatible with the units.
-- source:
--   SGA 4, exposé XVII, 5.1.4 (composition of derived functors), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The right derived functor of a composite, when the first functor preserves injectives -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.FundSucc.LC

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

private def composeDerivedUnit :
    (F ⋙ G).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

private def composeDerivedHom :
    (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerivedDesc
    (F ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) _ (composeDerivedUnit F G)

private lemma composeDerivedHom_fac (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (composeDerivedHom F G).app (DerivedCategory.Plus.Qh.obj K) =
      (composeDerivedUnit F G).app K :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerived_fac_app _ (HomotopyCategory.Plus.quasiIso A) _ _ K

set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_composeDerivedUnit
    (I : HomotopyCategory.Plus (InjectiveObject A))
    [IsIso (G.rightDerivedFunctorPlusUnit.app
      (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)))] :
    IsIso ((composeDerivedUnit F G).app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)) := by
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
  change IsIso ((composeDerivedUnit F G).app K)
  simp only [composeDerivedUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in

/-- `R⁺(F ⋙ G) ≅ R⁺F ⋙ R⁺G` when the unit of `R⁺G` is invertible on images of complexes of injectives. -/
def rightDerivedCompositionNatIsoOfUnits
    (hG : ∀ I : HomotopyCategory.Plus (InjectiveObject A),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  let η := composeDerivedHom F G
  have hη (K : DerivedCategory.Plus A) : IsIso (η.app K) := by
    obtain ⟨I, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙
        (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)) K
    rw [← NatTrans.isIso_app_iff_of_iso η e]
    let J := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
    change IsIso (η.app (DerivedCategory.Plus.Qh.obj J))
    have := hG I
    have h : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app J ≫
        η.app (DerivedCategory.Plus.Qh.obj J)) := by
      rw [composeDerivedHom_fac F G J]
      exact isIso_composeDerivedUnit F G I
    exact IsIso.of_isIso_comp_left ((F ⋙ G).rightDerivedFunctorPlusUnit.app J) _
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

/-- `R⁺(F ⋙ G) ≅ R⁺F ⋙ R⁺G` when `F` preserves injective objects. -/
def rightDerivedCompositionNatIso [F.PreservesInjectiveObjects] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  rightDerivedCompositionNatIsoOfUnits F G (fun I ↦ by
    let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
    have (i : ℤ) : Injective ((F.mapHomotopyCategoryPlus.obj K).obj.as.X i) :=
      F.injective_obj_of_injective
        (inferInstanceAs (Injective (((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I).obj.as.X i)))
    change IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K))
    infer_instance)

theorem rightDerivedCompositionNatIso_fac [F.PreservesInjectiveObjects]
    (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
        (Functor.associator _ _ _).hom).app K := by
  change (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
    (composeDerivedHom F G).app (DerivedCategory.Plus.Qh.obj K) =
      (composeDerivedUnit F G).app K
  exact composeDerivedHom_fac F G K

end WeilConjectures.PoincareDuality.FundSucc.LC



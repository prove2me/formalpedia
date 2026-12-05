-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedExchange_fac_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:54:01.39122+00:00
-- url     : https://prove2.me/submissions/755610d4-5638-4356-94d1-e7e434cf4de5

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedExchange_fac_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}
  {L₁ : C ⥤ D}
  {R₁ : D ⥤ C}
  {L₂ : E ⥤ F}
  {R₂ : F ⥤ E}

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY]
  [Category* HY']
  [Category* HX]
  [Category* HX']
  [Category* DY]
  [Category* DY']
  [Category* DX]
  [Category* DX']
  {Rf : DY ⥤ DX}
  {Rf' : DY' ⥤ DX'}
  {Lg : DX ⥤ DX'}
  {Rg : DX' ⥤ DX}
  {Rg' : DY' ⥤ DY}
  (A : Lg ⊣ Rg)
  (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

/-- The exchange of right derived functors read through the units -/
theorem _root_.solution (ε : F ⋙ G ≅ F' ⋙ G') (N : HomotopyCategory.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj N) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app N) ≫
          (rightDerivedExchange ε).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusExchange ε).app N) ≫
        G'.rightDerivedFunctorPlusUnit.app (F'.mapHomotopyCategoryPlus.obj N) ≫
          G'.rightDerivedFunctorPlus.map (F'.rightDerivedFunctorPlusUnit.app N) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective N
  have h1 := rightDerivedCompositionNatIso_fac_app F G ((HomotopyCategory.Plus.quotient A).obj L)
  have h2 := rightDerivedOfNatIso_fac_app ε ((HomotopyCategory.Plus.quotient A).obj L)
  have h3 := rightDerivedCompositionNatIso_fac_app F' G' ((HomotopyCategory.Plus.quotient A).obj L)
  have h1' : G.rightDerivedFunctorPlusUnit.app
        (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
      G.rightDerivedFunctorPlus.map
        (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
      (rightDerivedCompositionNatIso F G).inv.app
        (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app
            ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (F ⋙ G).rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L) := by
    rw [← cancel_mono ((rightDerivedCompositionNatIso F G).hom.app
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)))]
    simp only [Category.assoc]
    rw [h1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp
  simp only [rightDerivedExchange, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [reassoc_of% h1', reassoc_of% h2, h3]
  simp only [mapHomotopyCategoryPlusExchange, NatTrans.comp_app,
    mapHomotopyCategoryPlusIso_hom_app_quotient,
    mapHomotopyCategoryPlusCompIso_hom_app_quotient, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  refine qh_quotient_map_congr ?_ _
  ext n
  simp
  try erw [Category.comp_id, Category.id_comp]
  try erw [CategoryTheory.Functor.map_id]
  try rfl

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological
end

end

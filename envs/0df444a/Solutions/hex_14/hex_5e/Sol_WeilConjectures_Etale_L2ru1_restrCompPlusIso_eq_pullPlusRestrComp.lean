-- Prove2me | solution 1 for WeilConjectures.Etale.L2ru1.restrCompPlusIso_eq_pullPlusRestrComp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:37.810681+00:00
-- url     : https://prove2.me/submissions/fac74e9a-14a0-4102-a219-ccf8909677c8

import Mathlib
import Definitions.hex_1d.hex_4d.Def_WeilConjectures_Etale_PullPlusRestrComp
import Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso
import Definitions.hex_b2.hex_62.Def_WeilConjectures_Homological_PlusCompIso
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_12.hex_0f.Thm_WeilConjectures_Etale_L2ru1_restr_push_conj
import Theorems.hex_15.hex_e4.Thm_WeilConjectures_Etale_derivedCompIso_Q
import Theorems.hex_96.hex_ab.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_unit_fac
import Theorems.hex_f0.hex_40.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusAdjunction_unit_app_quotient

attribute [local instance] WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L2ru1.restrCompPlusIso_eq_pullPlusRestrComp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors ι_map_pullQIso plusQIso_naturality)
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso derivedNatIso_Q)
open WeilConjectures.Etale (derivedCompIso_Q)
open WeilConjectures.Homological (plusCompIso)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_inv_app_quotient mapHomotopyCategoryPlusIso_hom_app_quotient rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app mapHomotopyCategoryPlus_map_quotient qh_quotient_map_congr)
open WeilConjectures.Homological (exactLeftDerivedRightAdjunction exactLeftDerivedRightAdjunction_unit_fac mapHomotopyCategoryPlusAdjunction mapHomotopyCategoryPlusAdjunction_unit_app_quotient)

namespace WeilConjectures.Etale.L2ru1d

section Lecture

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C'] (P : C ⥤ C') [P.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

private lemma ι_map_pullFactors_hom (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      P.mapDerivedCategory.map (plusQIso L).hom ≫ P.mapDerivedCategoryFactors.hom.app L.obj ≫
        (plusQIso (P.mapCochainComplexPlus.obj L)).inv :=
  ι_map_pullQIso P L

private lemma ι_map_pullFactors_inv (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).inv.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      (plusQIso (P.mapCochainComplexPlus.obj L)).hom ≫ P.mapDerivedCategoryFactors.inv.app L.obj ≫
        P.mapDerivedCategory.map (plusQIso L).inv := by
  rw [← cancel_epi (DerivedCategory.Plus.ι.map
    ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L))),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, ι_map_pullFactors_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

omit [HasDerivedCategory C'] in
private lemma ι_map_Qh_quotient_map {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (plusQIso L).hom ≫ DerivedCategory.Q.map φ.hom ≫ (plusQIso L').inv := by
  rw [← cancel_mono (plusQIso L').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact plusQIso_naturality φ

end Lecture

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F₁ : A ⥤ B} {F₂ : B ⥤ C} {F₃ : A ⥤ C} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]

private lemma ι_map_plusCompIso (α : F₃ ≅ F₁ ⋙ F₂) (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((plusCompIso α).hom.app X) =
      (derivedNatIso α).hom.app (DerivedCategory.Plus.ι.obj X) ≫
        (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Plus.ι.obj X) :=
  congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
    (X := pullPlus F₃) (Y := pullPlus F₁ ⋙ pullPlus F₂)
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedNatIso α ≪≫ (derivedCompIso F₁ F₂).symm)).hom) X

private theorem plusCompIso_hom_app_quotient (α : F₃ ≅ F₁ ⋙ F₂) (L : CochainComplex.Plus A) :
    (pullFactors F₃).inv.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (plusCompIso α).hom.app (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
          (X := F₃.mapCochainComplexPlus.obj L)
          (Y := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj))) ≫
        (pullFactors F₂).inv.app ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
        (pullPlus F₂).map ((pullFactors F₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hc : (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Q.obj L.obj) =
      (F₁ ⋙ F₂).mapDerivedCategoryFactors.hom.app L.obj ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv.app L.obj) ≫
        F₂.mapDerivedCategoryFactors.inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj L.obj) ≫
        F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app L.obj) := by
    rw [← cancel_epi ((derivedCompIso F₁ F₂).hom.app (DerivedCategory.Q.obj L.obj)),
      Iso.hom_inv_id_app, derivedCompIso_Q]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← DerivedCategory.Q.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rfl
  have hn1 := (derivedNatIso α).hom.naturality (plusQIso L).hom
  have hn2 := (derivedCompIso F₁ F₂).inv.naturality (plusQIso L).hom
  have hn1' : (derivedNatIso α).hom.app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      F₃.mapDerivedCategory.map (plusQIso L).hom ≫ (derivedNatIso α).hom.app (DerivedCategory.Q.obj L.obj) ≫
        (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).inv := by
    rw [reassoc_of% hn1, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hn2' : (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).hom ≫
        (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Q.obj L.obj) ≫
        F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map (plusQIso L).inv) := by
    simp only [Functor.comp_map] at hn2
    rw [reassoc_of% hn2, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hm : (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app L.obj ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv.app L.obj =
      (ObjectProperty.homMk (P := CochainComplex.plus C)
        (X := F₃.mapCochainComplexPlus.obj L)
        (Y := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
        ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj)).hom := by
    ext n
    simp
    try erw [Category.comp_id]
  have hQ := derivedNatIso_Q α L.obj
  simp only [Functor.map_comp, ι_map_plusCompIso, ι_map_pullFactors_inv, ι_map_Qh_quotient_map]
  change _ = _ ≫ _ ≫ F₂.mapDerivedCategory.map (DerivedCategory.Plus.ι.map _)
  rw [ι_map_pullFactors_inv]
  erw [hn1', hn2', hQ, hc]
  have c1 : F₃.mapDerivedCategory.map (plusQIso L).inv ≫ F₃.mapDerivedCategory.map (plusQIso L).hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have c2 : (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).inv ≫
      (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% c1, Iso.inv_hom_id_app_assoc, reassoc_of% c2, Iso.inv_hom_id_app_assoc,
    ← DerivedCategory.Q.map_comp_assoc, hm]
  rw [CategoryTheory.Functor.map_comp (F₂.mapDerivedCategory), ← CategoryTheory.Functor.map_comp_assoc
    (F₂.mapDerivedCategory) (plusQIso (F₁.mapCochainComplexPlus.obj L)).inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_comp]
  rfl

private lemma natTrans_ext_of_unit {X Y : Type*} [Category* X] [Category* Y] {L : X ⥤ Y} {R R' : Y ⥤ X}
    (adj : L ⊣ R) {γ γ' : R ⟶ R'}
    (h : ∀ c, adj.unit.app c ≫ γ.app (L.obj c) = adj.unit.app c ≫ γ'.app (L.obj c)) : γ = γ' := by
  ext d
  have e : ∀ δ : R ⟶ R', δ.app d =
      (adj.unit.app (R.obj d) ≫ δ.app (L.obj (R.obj d))) ≫ R'.map (adj.counit.app d) := by
    intro δ
    rw [Category.assoc, ← δ.naturality, ← Category.assoc, adj.right_triangle_components]
    exact (Category.id_comp _).symm
  rw [e γ, e γ', h]

section Conj

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  {F₁ : A ⥤ B} {F₂ : B ⥤ C} {F₃ : A ⥤ C} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  {G₁ : B ⥤ A} {G₂ : C ⥤ B} {G₃ : C ⥤ A} [G₁.Additive] [G₂.Additive] [G₃.Additive]
  [G₂.PreservesInjectiveObjects]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (adj₃ : F₃ ⊣ G₃)

private theorem conjugateEquiv_plusCompIso (α : F₃ ≅ F₁ ⋙ F₂) (β : G₂ ⋙ G₁ ≅ G₃)
    (h : conjugateEquiv adj₃ (adj₁.comp adj₂) α.inv = β.inv) :
    conjugateEquiv (exactLeftDerivedRightAdjunction adj₃)
        ((exactLeftDerivedRightAdjunction adj₁).comp (exactLeftDerivedRightAdjunction adj₂))
        (plusCompIso α).inv =
      (rightDerivedOfNatIso β.symm).hom ≫ (rightDerivedCompositionNatIso G₂ G₁).hom := by
  apply natTrans_ext_of_unit (exactLeftDerivedRightAdjunction adj₃)
  intro c
  rw [unit_conjugateEquiv]
  symm
  let N₁ : 𝟭 _ ⟶ pullPlus F₃ ⋙ G₂.rightDerivedFunctorPlus ⋙ G₁.rightDerivedFunctorPlus :=
    (exactLeftDerivedRightAdjunction adj₃).unit ≫ Functor.whiskerLeft (pullPlus F₃)
      ((rightDerivedOfNatIso β.symm).hom ≫ (rightDerivedCompositionNatIso G₂ G₁).hom)
  let N₂ : 𝟭 _ ⟶ pullPlus F₃ ⋙ G₂.rightDerivedFunctorPlus ⋙ G₁.rightDerivedFunctorPlus :=
    ((exactLeftDerivedRightAdjunction adj₁).comp (exactLeftDerivedRightAdjunction adj₂)).unit ≫
      Functor.whiskerRight (plusCompIso α).inv (G₂.rightDerivedFunctorPlus ⋙ G₁.rightDerivedFunctorPlus)
  have hN : N₁ = N₂ := by
    refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) ?_
    intro X
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective X
    simp only [N₁, N₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← cancel_mono ((G₂.rightDerivedFunctorPlus ⋙ G₁.rightDerivedFunctorPlus).map
      ((pullFactors F₃).hom.app ((HomotopyCategory.Plus.quotient A).obj L)))]

    have n := ((rightDerivedOfNatIso β.symm).hom ≫ (rightDerivedCompositionNatIso G₂ G₁).hom).naturality
      ((pullFactors F₃).hom.app ((HomotopyCategory.Plus.quotient A).obj L))
    simp only [NatTrans.comp_app, Category.assoc] at n
    have hu₃ := exactLeftDerivedRightAdjunction_unit_fac adj₃ ((HomotopyCategory.Plus.quotient A).obj L)
    have hβ := rightDerivedOfNatIso_fac_app β.symm
      ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L))
    have hcomp := rightDerivedCompositionNatIso_fac_app G₂ G₁
      ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L))
    simp only [Category.assoc]
    erw [← n]
    rw [← Category.assoc, hu₃, Category.assoc]
    erw [reassoc_of% hβ, hcomp]

    have hΦ : (plusCompIso α).inv.app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (pullFactors F₃).hom.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (pullPlus F₂).map ((pullFactors F₁).hom.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (pullFactors F₂).hom.app ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
          (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
          (Y := F₃.mapCochainComplexPlus.obj L)
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app L.obj))) := by
      rw [← cancel_epi ((pullFactors F₃).inv.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (plusCompIso α).hom.app (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)))]
      have hab : (ObjectProperty.homMk (P := CochainComplex.plus C)
            (X := F₃.mapCochainComplexPlus.obj L)
            (Y := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
            ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj)) ≫
          (ObjectProperty.homMk (P := CochainComplex.plus C)
            (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
            (Y := F₃.mapCochainComplexPlus.obj L)
            ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app L.obj)) = 𝟙 _ := by
        ext n
        simp
        rfl
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
      rw [reassoc_of% (plusCompIso_hom_app_quotient α L)]
      erw [← CategoryTheory.Functor.map_comp_assoc (pullPlus F₂), Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hab,
        CategoryTheory.Functor.map_id]
      rfl
    have s1 : (exactLeftDerivedRightAdjunction adj₂).unit.app
          ((pullPlus F₁).obj (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L))) ≫
        G₂.rightDerivedFunctorPlus.map
          ((pullPlus F₂).map ((pullFactors F₁).hom.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
            (pullFactors F₂).hom.app
              ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
            DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
              (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
              (Y := F₃.mapCochainComplexPlus.obj L)
              (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                L.obj)))) =
      (pullFactors F₁).hom.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj₂).unit.app
            ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
          G₂.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map
              (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
              (Y := F₃.mapCochainComplexPlus.obj L)
              (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                L.obj)))) ≫
        G₂.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L)) := by
      have a1 := (exactLeftDerivedRightAdjunction adj₂).unit.naturality
        ((pullFactors F₁).hom.app ((HomotopyCategory.Plus.quotient A).obj L))
      have a2 := exactLeftDerivedRightAdjunction_unit_fac adj₂
        ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L))
      have a3 := G₂.rightDerivedFunctorPlusUnit.naturality ((HomotopyCategory.Plus.quotient C).map
              (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
              (Y := F₃.mapCochainComplexPlus.obj L)
              (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                L.obj)))
      simp only [Functor.id_map, Functor.comp_map] at a1 a3
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      erw [← reassoc_of% a1, reassoc_of% a2, ← a3]
      try simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have s2 : (exactLeftDerivedRightAdjunction adj₁).unit.app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        G₁.rightDerivedFunctorPlus.map
          ((pullFactors F₁).hom.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
            DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj₂).unit.app
                ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
              G₂.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map
                  (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
                  (Y := F₃.mapCochainComplexPlus.obj L)
                  (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                    L.obj)))) ≫
            G₂.rightDerivedFunctorPlusUnit.app
              ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L))) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj₁).unit.app
            ((HomotopyCategory.Plus.quotient A).obj L) ≫
          G₁.mapHomotopyCategoryPlus.map ((mapHomotopyCategoryPlusAdjunction adj₂).unit.app
                ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
              G₂.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map
                  (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
                  (Y := F₃.mapCochainComplexPlus.obj L)
                  (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                    L.obj))))) ≫
        G₁.rightDerivedFunctorPlusUnit.app
          (G₂.mapHomotopyCategoryPlus.obj
            ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L))) ≫
        G₁.rightDerivedFunctorPlus.map
          (G₂.rightDerivedFunctorPlusUnit.app
            ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L))) := by
      have b1 := exactLeftDerivedRightAdjunction_unit_fac adj₁ ((HomotopyCategory.Plus.quotient A).obj L)
      have b2 := G₁.rightDerivedFunctorPlusUnit.naturality
        ((mapHomotopyCategoryPlusAdjunction adj₂).unit.app
                ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
              G₂.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map
                  (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
                  (Y := F₃.mapCochainComplexPlus.obj L)
                  (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app
                    L.obj))))
      simp only [Functor.comp_map] at b2
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, b1, Category.assoc,
        CategoryTheory.Functor.map_comp]
      erw [← reassoc_of% b2]
      try simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [Adjunction.comp_unit_app]
    simp only [Functor.comp_map, Category.assoc, ← CategoryTheory.Functor.map_comp]
    erw [hΦ, s1, s2]
    have hdeg : ∀ K : A, adj₃.unit.app K ≫ β.inv.app (F₃.obj K) =
        adj₁.unit.app K ≫ G₁.map (adj₂.unit.app (F₁.obj K)) ≫ G₁.map (G₂.map (α.inv.app K)) := by
      intro K
      have := unit_conjugateEquiv adj₃ (adj₁.comp adj₂) α.inv K
      rw [h] at this
      simpa [Adjunction.comp_unit_app] using this
    simp only [mapHomotopyCategoryPlusAdjunction_unit_app_quotient,
      mapHomotopyCategoryPlusIso_hom_app_quotient, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
      mapHomotopyCategoryPlus_map_quotient, ← CategoryTheory.Functor.map_comp_assoc,
      ← CategoryTheory.Functor.map_comp]
    refine qh_quotient_map_congr ?_ _
    ext n
    simp
    erw [Category.comp_id]
    exact hdeg (L.obj.X n)
  simpa [N₁, N₂] using congrArg (fun τ ↦ τ.app c) hN

end Conj

end WeilConjectures.Etale.L2ru1d

namespace WeilConjectures.Etale.L2ru1

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (injective_pushforward)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle (derivedPushCompositionNatIso_hom_eq)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance l2ru1PushPreservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ injective_pushforward f _⟩

/-- Two constructions of the composition isomorphism of derived restrictions agree -/
theorem _root_.solution {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v]
    (t : T ⟶ P) [IsOpenImmersion t] :
    restrCompPlusIso v t = (pullPlusRestrComp v t).symm := by
  have key := WeilConjectures.Etale.L2ru1d.conjugateEquiv_plusCompIso (restrAdj t) (restrAdj v) (restrAdj (v ≫ t))
    (restrCompIso v t) (smallEtalePushforwardComp v t) (restr_push_conj v t)
  apply Iso.ext
  apply (conjugateEquiv (restrDerivedAdj (v ≫ t)) ((restrDerivedAdj t).comp (restrDerivedAdj v))).injective
  change conjugateEquiv _ _ ((conjugateEquiv _ _).symm (derivedPushCompositionNatIso v t).hom) = _
  rw [Equiv.apply_symm_apply, derivedPushCompositionNatIso_hom_eq]
  exact key.symm

end WeilConjectures.Etale.L2ru1
end

end

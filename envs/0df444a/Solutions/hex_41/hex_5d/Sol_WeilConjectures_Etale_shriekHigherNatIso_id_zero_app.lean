-- Prove2me | solution 1 for WeilConjectures.Etale.shriekHigherNatIso_id_zero_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:01:03.888478+00:00
-- url     : https://prove2.me/submissions/82b335b8-358e-4784-b458-7699a36a0620

import Mathlib
import Definitions.hex_66.hex_33.Def_WeilConjectures_Etale_ShriekHigherNatIsoIdZeroAppDefs
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
import Theorems.hex_4b.hex_bf.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactSingle_resolution_fac
import Theorems.hex_95.hex_8c.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_single_of_iso_id

attribute [local instance] WeilConjectures.Etale.r2czShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekHigherNatIso_id_zero_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_single_quotient_fac
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] (X : B) :
    let HD := DerivedCategory.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0) HD ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app
        ((CochainComplex.singleFunctor B 0).obj X) =
      (singleObjHomologySelfIso (.up ℤ) 0 X).inv := by
  intro HD c
  have hs :
      (((SingleFunctors.evaluation B (DerivedCategory B) 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso B)).hom.app X) = 𝟙 _ := by
    exact NatTrans.congr_app (DerivedCategory.singleFunctorsPostcompQIso_hom_hom B 0) X
  have hc : c.hom.app X =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app
          ((CochainComplex.singleFunctor B 0).obj X) ≫
        (singleObjHomologySelfIso (.up ℤ) 0 X).hom := by
    simp only [c, DerivedCategory.Plus.singleFunctorιIso,
      DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, hs, Iso.refl_hom, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      DerivedCategory.singleFunctorIsoCompQ, HomologicalComplex.homologyFunctorSingleIso,
      NatIso.ofComponents_hom_app]
    repeat' first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp] |
      erw [Category.comp_id]
    all_goals rfl
  apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) 0 X).hom).mp
  calc
    _ = c.inv.app X ≫ c.hom.app X := by
      erw [hc]
      try simp only [Category.assoc]
      all_goals rfl
    _ = 𝟙 _ := c.inv_hom_id_app X
    _ = _ := (singleObjHomologySelfIso (.up ℤ) 0 X).inv_hom_id.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_resolution_augmentation
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {X : B} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) ≫
      (extendReadNatIsoReadback B 0).hom.app R.cocomplex =
    (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
  intro H c
  let HD := DerivedCategory.homologyFunctor B 0
  let LN : CochainComplex B ℕ := R.cocomplex
  let LZ : CochainComplex B ℤ := R.cochainComplex
  let SZ : CochainComplex B ℤ := (CochainComplex.singleFunctor B 0).obj X
  let SN : CochainComplex B ℕ := (single B (.up ℕ) 0).obj X
  let LR : CochainComplex.Plus B := resolutionPlus R
  let qR : DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj LR) ≅
      DerivedCategory.Q.obj LZ := plusQIso LR
  have hι : DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X ≫
        DerivedCategory.Q.map R.ι' ≫ qR.inv := by
    unfold toResolutionPlus
    exact DerivedCategory.Plus.ι.map_preimage _
  have hb : (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map qR.hom ≫ (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ := by
    change (𝟙 _ ≫ HD.map qR.hom ≫ 𝟙 _ ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ) = _
    simp only [Category.id_comp, Category.comp_id]
  have hn := (DerivedCategory.homologyFunctorFactors B 0).hom.naturality R.ι'
  change HD.map (DerivedCategory.Q.map R.ι') ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ =
    (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 at hn
  have hq : H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 := by
    change HD.map (DerivedCategory.Plus.ι.map (toResolutionPlus R)) ≫ _ = _
    rw [hb, hι]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    exact congrArg (HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫ ·) hn
  have hz : (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom =
      (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
    let m : LN.homology 0 ⟶ LN.X 0 :=
      (CochainComplex.isoHomologyπ₀ LN).inv ≫ LN.iCycles 0
    apply (cancel_mono m).mp
    have hN : (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 ≫ m =
        (singleObjXSelf (.up ℕ) 0 X).inv ≫ R.ι.f 0 := by
      dsimp only [m]
      rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc]
      rw [← singleObjCyclesSelfIso_inv_homologyπ]
      simp only [Category.assoc, isoHomologyπ_hom_inv_id_assoc]
      erw [cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp only [Category.assoc]
    rw [hN]
    dsimp only [m]
    rw [← singleObjCyclesSelfIso_inv_homologyπ]
    simp only [Category.assoc]
    rw [homologyπ_naturality_assoc]
    erw [homologyπ_extendHomologyIso_hom_assoc]
    erw [isoHomologyπ_hom_inv_id_assoc]
    erw [extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
      singleObjCyclesSelfIso_inv_iCycles_assoc, R.ι'_f_zero]
    dsimp only [LN, LZ]
    simp only [InjectiveResolution.cochainComplexXIso, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      CochainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp]
    exact (Category.id_comp (R.ι.f 0)).symm
  calc
    _ = (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom := by
      rw [reassoc_of% hq, reassoc_of% (zeroReadback_single_quotient_fac X)]
      rfl
    _ = _ := hz

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (extendMapG extendMapG_f)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso mapExtendIso mapExtendComponent)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_mapped_resolution_tail
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    let H := DerivedCategory.Plus.homologyFunctor B 0
    H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
      (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
  intro J d H
  let N : CochainComplex B ℕ :=
    (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let K : CochainComplex B ℤ := N.extend ComplexShape.embeddingUpNat
  let L : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex
  let a : K ⟶ L := d.hom.hom
  let b : L ⟶ K := (extendPushNatIso F).hom.app R.cocomplex
  let u : K ⟶ K := a ≫ b
  let e₀ : L.X 0 ≅ K.X 0 := mapExtendComponent F R.cocomplex (.ofNat 0)
  have hu₀ : u.f 0 = 𝟙 (K.X 0) := by
    change (mapExtendIso F R.cocomplex).inv.f 0 ≫
      (extendMapG F ComplexShape.embeddingUpNat
        (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex))).f 0 = 𝟙 (K.X 0)
    erw [extendMapG_f F ComplexShape.embeddingUpNat _ (i := 0) rfl]
    erw [HomologicalComplex.id_f, Category.id_comp]
    change e₀.inv ≫ e₀.hom = 𝟙 (K.X 0)
    exact e₀.inv_hom_id
  have huC : cyclesMap u 0 = 𝟙 (K.cycles 0) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [cyclesMap_i, hu₀, Category.comp_id, Category.id_comp]
  have huH : homologyMap u 0 = 𝟙 (K.homology 0) := by
    apply (cancel_epi (K.homologyπ 0)).mp
    rw [homologyπ_naturality, huC, Category.id_comp, Category.comp_id]
  have hH : homologyMap a 0 ≫ homologyMap b 0 = 𝟙 (K.homology 0) := by
    rw [← homologyMap_comp]
    exact huH
  have hn := (cochainPlusHomologyNatIsoReadback B 0).hom.naturality d.hom
  change H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      homologyMap a 0 at hn
  have hp : (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
      homologyMap b 0 ≫ (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
    change (𝟙 _ ≫ homologyMap b 0 ≫ 𝟙 _ ≫
      (extendReadNatIsoReadback B 0).hom.app N) = _
    simp only [Category.id_comp, Category.comp_id] <;> rfl
  rw [reassoc_of% hn, hp]
  rw [reassoc_of% hH]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.PoincareDuality.TraceFK

theorem rightDerivedZero_augmentation_homology
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {X : A} (R : InjectiveResolution X) :
    let a := (singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι
    (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      homologyMap a 0 =
    R.toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)).hom := by
  intro a
  let S := (single B (ComplexShape.up ℕ) 0).obj (F.obj X)
  let M := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  apply (cancel_mono (CochainComplex.isoHomologyπ₀ M).inv).mp
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality]
  rw [← singleObjCyclesSelfIso_inv_homologyπ]
  change ((singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      (CochainComplex.isoHomologyπ₀ S).hom) ≫
        ((CochainComplex.isoHomologyπ₀ S).inv ≫ cyclesMap a 0) =
    (R.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ M).hom) ≫
      (CochainComplex.isoHomologyπ₀ M).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (M.iCycles 0)).mp
  rw [Category.assoc, cyclesMap_i, R.toRightDerivedZero'_comp_iCycles F]
  erw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
  have hcoeff := singleZero_coefficient_transport F X (Y := M.X 0) (F.map (R.ι.f 0))
  set_option backward.isDefEq.respectTransparency false in
    simpa only [a, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc] using hcoeff

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem derivedPushReadbackIso_zero_exact_fac
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    (derivedPushReadbackIso F R 0).hom =
      H.map ((rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) ≫
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
  intro H c
  let J := exactMappedInjectiveResolution F R
  let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
    ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
  let a := (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X
  let bJ : H.obj (DerivedCategory.Plus.Q.obj (resolutionPlus J)) ⟶
      J.cochainComplex.homology 0 :=
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J)
  let eJ : J.cochainComplex.homology 0 ⟶ J.cocomplex.homology 0 :=
    (extendReadNatIsoReadback B 0).hom.app J.cocomplex
  have ha := rightDerivedExactSingle_resolution_fac F R
  have hD : (derivedPushReadbackIso F R 0).hom =
      H.map (derivedPushResolutionIso F R).hom ≫
        (cochainPlusHomologyNatIsoReadback B 0).hom.app
          (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
        (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex := rfl
  have haH : H.map (derivedPushResolutionIso F R).hom =
      H.map a ≫ H.map (toResolutionPlus J) ≫ H.map (DerivedCategory.Plus.Q.map d.hom) := by
    have hh := congrArg H.map ha
    simpa only [a, J, d, CategoryTheory.Functor.map_comp, Category.assoc] using hh.symm
  have ht := zeroReadback_mapped_resolution_tail F R
  have hJ : c.inv.app (F.obj X) ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 :=
    zeroReadback_resolution_augmentation J
  have hJN : H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
    have hh := congrArg (c.hom.app (F.obj X) ≫ ·) hJ
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hh
  have hN : (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 =
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
    simpa only [J, exactMappedInjectiveResolution] using
      (rightDerivedZero_augmentation_homology F R)
  calc
    _ = H.map a ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ := by
      rw [hD, haH]
      simp only [Category.assoc]
      rw [ht]
    _ = H.map a ≫ c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
      rw [hJN]
    _ = _ := congrArg (fun v => H.map a ≫ c.hom.app (F.obj X) ≫ v) hN

theorem rightDerivedPlusReadNatIso_zero_exact
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (X : A) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let S := DerivedCategory.Plus.singleFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
      (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) =
      (rightDerivedPlusReadNatIso F 0).hom.app X ≫
        F.rightDerivedZeroIsoSelf.hom.app X := by
  intro H S c
  let R := injectiveResolution X
  let a := H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X)
  have hframe := derivedPushReadbackIso_zero_exact_fac F R
  have hunit := R.toRightDerivedZero_eq F
  change a = ((derivedPushReadbackIso F R 0).hom ≫ (R.isoRightDerivedObj F 0).inv) ≫
    F.rightDerivedZeroIsoSelf.hom.app X
  rw [hframe]
  symm
  calc
    _ = a ≫ (R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom ≫
        (R.isoRightDerivedObj F 0).inv) ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      simp only [a, H, S, c, Category.assoc]
    _ = a ≫ F.toRightDerivedZero.app X ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      rw [← hunit]
    _ = a := by
      exact (congrArg (a ≫ ·) (F.rightDerivedZeroIsoSelf_inv_hom_id_app X)).trans
        (Category.comp_id a)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of compactly supported direct image along $(\iota,1_Y)$ -/
theorem _root_.solution {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (F : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso ι (𝟙 Y) 0).hom.app F ≫
        (higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).hom.app ((shriek ι).obj F) =
      (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
          ((pushIdPlus Y).hom.app ((pullPlus (shriek ι)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
            (exactPlusSingleNatIso (shriek ι) 0).hom.app F) ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj F) := by
  let F₀ := smallEtalePushforward (𝟙 Y)
  haveI : PreservesFiniteColimits F₀ :=
    preservesFiniteColimits_of_natIso (smallEtalePushforwardId Y).symm
  have : F₀.PreservesInjectiveObjects := ⟨fun {_} hI ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward (𝟙 Y) _⟩
  let G := (shriek ι).obj F
  have h2 : (WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso (𝟙 Y) 0).inv.app G ≫
      (higherDirectImageZeroIso (𝟙 Y)).hom.app G = F₀.rightDerivedZeroIsoSelf.hom.app G := by
    simp [WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso]; rfl
  have h3 : (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
        ((WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso F₀).hom.app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj G) ≫ (exactPlusSingleNatIso F₀ 0).hom.app G) ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app (F₀.obj G) =
      (WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso F₀ 0).hom.app G ≫
        F₀.rightDerivedZeroIsoSelf.hom.app G :=
    WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso_zero_exact F₀ G
  have h5 := WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id F₀ (smallEtalePushforwardId Y) 0 G
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.assoc, Functor.comp_map]
  erw [reassoc_of% h2, Category.id_comp]
  erw [← reassoc_of% h3]
  have h6 := (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.naturality
    ((smallEtalePushforwardId Y).hom.app G)
  have h6' : (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app (F₀.obj G) ≫
      (smallEtalePushforwardId Y).hom.app G =
      (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map ((smallEtalePushforwardId Y).hom.app G)) ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app G := h6.symm
  have key : (derivedPush (𝟙 Y)).map ((exactPlusSingleNatIso (shriek ι) 0).hom.app F) ≫
      ((WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso F₀).hom.app
          ((DerivedCategory.Plus.singleFunctor _ 0).obj G) ≫ (exactPlusSingleNatIso F₀ 0).hom.app G) ≫
        (DerivedCategory.Plus.singleFunctor _ 0).map ((smallEtalePushforwardId Y).hom.app G) =
      (pushIdPlus Y).hom.app ((pullPlus (shriek ι)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
        (exactPlusSingleNatIso (shriek ι) 0).hom.app F := by
    rw [Category.assoc, h5]
    exact (pushIdPlus Y).hom.naturality _
  rw [← key]
  simp only [Functor.map_comp, Category.assoc]
  erw [h6']

end WeilConjectures.Etale
end

end

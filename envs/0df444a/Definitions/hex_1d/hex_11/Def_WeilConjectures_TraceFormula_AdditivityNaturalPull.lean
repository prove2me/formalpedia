-- Prove2me | Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
-- name    : WeilConjectures_TraceFormula_AdditivityNaturalPull
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:59.780999+00:00
-- url     : https://prove2.me/theorems/1d1123f4-0b9d-59ae-a07c-4cb841912783
-- title:
--   Exact functors on bounded-below derived categories and their compatibility with shifts
-- statement:
--   For an exact functor $P:C\to C'$ of abelian categories:
--   - `pullPlus P`: the induced functor $D^+(C)\to D^+(C')$, commuting with shifts; `pullPlusιIso`, `qhιIso`, `pullFactors`, `pullQIso`: its factorisation through homotopy categories and its value on the image of a complex;
--   - `rhoUnit`, `rho`, `rhoShiftL`, `rhoShiftR`, `rhoCx`: for $P$ preserving injectives, the comparison $P\circ RF\to R(F')\circ P$ of right derived functors and its compatibility with shifts and complexes;
--   - `sesZeta₁`, `sesZeta₃`, `rhoSes₁`–`rhoSes₃`, `rhoTriangleMap`: these comparisons on the triangles of short exact sequences;
--   - instances: the images of complexes strictly $\ge n$ remain strictly $\ge n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_31.Def_WeilConjectures_TraceFormula_AdditivityNaturalCommShift
import Definitions.hex_bd.hex_62.Def_WeilConjectures_TraceFormula_AdditivityNaturalLES
import Definitions.hex_95.hex_ef.Def_WeilConjectures_TraceFormula_AdditivityTriangle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors on bounded-below derived categories and their compatibility with shifts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj DerivedCategory.TStructure

section Pull

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C']
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

lemma pullPlus_prop (K : DerivedCategory.Plus C) :
    t.plus (P.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K)) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj n
  have : CochainComplex.IsStrictlyGE ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact P.map_isZero (L.isZero_of_isStrictlyGE n q hq)
  have : t.IsGE (DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) n :=
    inferInstance
  let e' : P.mapDerivedCategory.obj K.obj ≅
      DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
    P.mapDerivedCategory.mapIso e ≪≫ P.mapDerivedCategoryFactors.app L
  exact ⟨n, t.isGE_of_iso e'.symm n⟩

/-- The functor on bounded-below derived categories induced by an exact functor `P`. -/
def pullPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus C' :=
  t.plus.lift (DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory) (pullPlus_prop P)

/-- `pullPlus P` commutes with shifts. Registered as an instance. -/
instance instCommShiftPlusPullPlusInt : (pullPlus P).CommShift ℤ :=
  inferInstanceAs ((t.plus.lift (DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory)
    (pullPlus_prop P)).CommShift ℤ)

/-- `pullPlus P` followed by the inclusion is `P` on the full derived category. -/
abbrev pullPlusιIso : pullPlus P ⋙ DerivedCategory.Plus.ι ≅
    DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory :=
  t.plus.liftCompιIso _ _

/-- `pullPlusιIso` is compatible with shifts. Registered as an instance. -/
instance instCommShiftPlusDerivedCategoryHomFunctorPullPlusiotaIsoInt : NatTrans.CommShift (pullPlusιIso P).hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

variable (C) in

/-- Compatibility of the localization functors of bounded-below and full homotopy categories. -/
abbrev qhιIso : DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.ι ≅
    HomotopyCategory.Plus.ι C ⋙ DerivedCategory.Qh :=
  t.plus.liftCompιIso _ _

/-- `qhιIso` is compatible with shifts. Registered as an instance. -/
instance instCommShiftPlusDerivedCategoryHomFunctorQhiotaIsoInt : NatTrans.CommShift (qhιIso C).hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

/-- `qhιIso` is compatible with shifts on the target category. Registered as an instance. -/
instance instCommShiftPlusDerivedCategoryHomFunctorQhiotaIsoInt_1 : NatTrans.CommShift (qhιIso C').hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

/-- Auxiliary isomorphism used to build `pullFactors`. -/
def pullFactorsAux : (DerivedCategory.Plus.Qh ⋙ pullPlus P) ⋙ DerivedCategory.Plus.ι ≅
    (P.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙ DerivedCategory.Plus.ι :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pullPlusιIso P) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (qhιIso C) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ P.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (mapHCPιIso P).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (qhιIso C').symm ≪≫
    (Functor.associator _ _ _).symm

/-- `pullFactorsAux` is compatible with shifts. Registered as an instance. -/
instance instCommShiftPlusDerivedCategoryHomFunctorPullFactorsAuxInt : NatTrans.CommShift (pullFactorsAux P).hom ℤ := by
  dsimp only [pullFactorsAux, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

/-- `pullPlus P` restricted along the localization of the homotopy category is `P` on homotopy categories. -/
def pullFactors : DerivedCategory.Plus.Qh ⋙ pullPlus P ≅
    P.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  (t.plus.fullyFaithfulι.whiskeringRight _).preimageIso (pullFactorsAux P)

lemma whiskerRight_pullFactors :
    Functor.whiskerRight (pullFactors P).hom DerivedCategory.Plus.ι = (pullFactorsAux P).hom :=
  (t.plus.fullyFaithfulι.whiskeringRight _).map_preimage _

/-- `pullFactors` is compatible with shifts. Registered as an instance. -/
instance pullFactors_commShift : NatTrans.CommShift (pullFactors P).hom ℤ := by
  have : NatTrans.CommShift
      (Functor.whiskerRight (pullFactors P).hom DerivedCategory.Plus.ι) ℤ := by
    rw [whiskerRight_pullFactors]; infer_instance
  exact natTransCommShift_of_whiskerRight DerivedCategory.Plus.ι _

/-- `pullPlus P` on the image of a complex `L` is the image of `P(L)`. -/
def pullQIso (L : CochainComplex.Plus C) :
    (pullPlus P).obj (DerivedCategory.Plus.Q.obj L) ≅
      DerivedCategory.Plus.Q.obj (P.mapCochainComplexPlus.obj L) :=
  (pullFactors P).app ((HomotopyCategory.Plus.quotient C).obj L)

@[reassoc]
lemma pullQIso_naturality {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    (pullPlus P).map (DerivedCategory.Plus.Q.map φ) ≫ (pullQIso P L').hom =
      (pullQIso P L).hom ≫ DerivedCategory.Plus.Q.map (P.mapCochainComplexPlus.map φ) :=
  (pullFactors P).hom.naturality ((HomotopyCategory.Plus.quotient C).map φ)

set_option backward.isDefEq.respectTransparency false in
lemma ι_map_pullQIso (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map (pullQIso P L).hom =
      P.mapDerivedCategory.map (plusQIso L).hom ≫ P.mapDerivedCategoryFactors.hom.app L.obj ≫
        (plusQIso (P.mapCochainComplexPlus.obj L)).inv := by
  have h := congr_app (whiskerRight_pullFactors P) ((HomotopyCategory.Plus.quotient C).obj L)
  refine h.trans ?_
  simp only [pullFactorsAux, plusQIso, ObjectProperty.liftCompιIso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  erw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp [Functor.mapHomotopyCategoryFactors]
  erw [Category.id_comp, P.mapDerivedCategory.map_id, Category.id_comp]
  rfl

omit [HasDerivedCategory C] [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
lemma ι_map_shift {K L : DerivedCategory.Plus C'} (f : K ⟶ L) :
    DerivedCategory.Plus.ι.map (f⟦(1 : ℤ)⟧') =
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app K ≫
        (DerivedCategory.Plus.ι.map f)⟦(1 : ℤ)⟧' ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app L := by
  rw [← Category.assoc, ← Functor.commShiftIso_hom_naturality, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma ι_map_pullPlus_commShift (K : DerivedCategory.Plus C) :
    DerivedCategory.Plus.ι.map (((pullPlus P).commShiftIso (1 : ℤ)).hom.app K) =
      P.mapDerivedCategory.map ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app K) ≫
        (P.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Plus.ι.obj K) ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app ((pullPlus P).obj K) := by
  have h := NatTrans.shift_app_comm (pullPlusιIso P).hom (1 : ℤ) K
  simp only [Functor.commShiftIso_comp_hom_app, ObjectProperty.liftCompιIso, Iso.refl_hom,
    NatTrans.id_app] at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  rw [← cancel_mono ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app ((pullPlus P).obj K))]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact h

section SES

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ)
  [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

/-- Termwise application of an additive functor preserves strict lower bounds. Registered as an instance. -/
instance mapCx_isStrictlyGE (K : CochainComplex C ℤ) [K.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  exact P.map_isZero (K.isZero_of_isStrictlyGE n q hq)

/-- The first term of a mapped short complex stays strictly `≥ n`. Registered as an instance. -/
instance instIsStrictlyGEX1HomologicalComplexIntUpMapCochainComplexMapHomologicalComplex : CochainComplex.IsStrictlyGE (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))).X₁ n :=
  mapCx_isStrictlyGE P n S.X₁
/-- The middle term of a mapped short complex stays strictly `≥ n`. Registered as an instance. -/
instance instIsStrictlyGEX2HomologicalComplexIntUpMapCochainComplexMapHomologicalComplex : CochainComplex.IsStrictlyGE (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))).X₂ n :=
  mapCx_isStrictlyGE P n S.X₂
/-- The third term of a mapped short complex stays strictly `≥ n`. Registered as an instance. -/
instance instIsStrictlyGEX3HomologicalComplexIntUpMapCochainComplexMapHomologicalComplex : CochainComplex.IsStrictlyGE (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))).X₃ n :=
  mapCx_isStrictlyGE P n S.X₃

set_option backward.isDefEq.respectTransparency false in

theorem pull_sesδ :
    (pullQIso P (toPlus S n).X₃).hom ≫ sesδ (shortExact_map P hS) n =
      (pullPlus P).map (sesδ hS n) ≫ ((pullPlus P).commShiftIso (1 : ℤ)).hom.app _ ≫
        ((pullQIso P (toPlus S n).X₁).hom)⟦(1 : ℤ)⟧' := by
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp]
  rw [ι_map_pullQIso, ι_map_pullPlus_commShift,
    show DerivedCategory.Plus.ι.map (sesδ (shortExact_map P hS) n) = _ from
      Functor.map_preimage _ _]
  have h₁ : DerivedCategory.Plus.ι.map ((pullPlus P).map (sesδ hS n)) =
      P.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (sesδ hS n)) := rfl
  rw [h₁, show DerivedCategory.Plus.ι.map (sesδ hS n) = _ from Functor.map_preimage _ _]
  rw [ι_map_shift, ι_map_pullQIso]
  simp only [Category.assoc, Functor.map_comp]
  congr 1
  erw [Iso.inv_hom_id_assoc]
  have hA : P.mapDerivedCategory.map ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
      (DerivedCategory.Plus.Q.obj (toPlus S n).X₁)) ≫ P.mapDerivedCategory.map
      ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
        (DerivedCategory.Plus.Q.obj (toPlus S n).X₁)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact P.mapDerivedCategory.map_id _
  have hC := (P.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.naturality
    (plusQIso (toPlus S n).X₁).inv
  simp only [Functor.comp_map] at hC
  have key := map_triangleOfSESδ P hS
  rw [reassoc_of% hA]
  erw [Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% hC, ← Functor.map_comp_assoc (shiftFunctor (DerivedCategory C') (1 : ℤ)),
    ← P.mapDerivedCategory.map_comp, Iso.inv_hom_id, P.mapDerivedCategory.map_id,
    (shiftFunctor (DerivedCategory C') (1 : ℤ)).map_id, Category.id_comp]
  erw [reassoc_of% key]
  rfl

end SES

end Pull

section Rho

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives C']
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive] (γ : F ⟶ P ⋙ F')

/-- Unit-level comparison used to define `rho`. -/
def rhoUnit : Fh F ⟶ DerivedCategory.Plus.Qh ⋙ (pullPlus P ⋙ F'.rightDerivedFunctorPlus) :=
  Functor.whiskerRight (gammaP P γ) DerivedCategory.Plus.Qh ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft P.mapHomotopyCategoryPlus F'.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pullFactors P).inv F'.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

omit [EnoughInjectives C] in
lemma rhoUnit_app (K : HomotopyCategory.Plus C) :
    (rhoUnit P γ).app K = DerivedCategory.Plus.Qh.map ((gammaP P γ).app K) ≫
      F'.rightDerivedFunctorPlusUnit.app (P.mapHomotopyCategoryPlus.obj K) ≫
        F'.rightDerivedFunctorPlus.map ((pullFactors P).inv.app K) := by
  simp [rhoUnit]

/-- The comparison `P ∘ RF ⟶ RF' ∘ P` of right derived functors on bounded-below derived categories. -/
def rho : F.rightDerivedFunctorPlus ⟶ pullPlus P ⋙ F'.rightDerivedFunctorPlus :=
  F.rightDerivedFunctorPlus.descOfIsLeftKanExtension F.rightDerivedFunctorPlusUnit _
    (rhoUnit P γ)

@[reassoc]
lemma rho_fac (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (rho P γ).app (DerivedCategory.Plus.Qh.obj K) =
      (rhoUnit P γ).app K :=
  F.rightDerivedFunctorPlus.descOfIsLeftKanExtension_fac_app _ _ _ K

/-- Compatibility of `rho` with shift on the source side. -/
def rhoShiftL : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ F.rightDerivedFunctorPlus ⟶
    pullPlus P ⋙ F'.rightDerivedFunctorPlus ⋙ shiftFunctor (DerivedCategory.Plus D) (1 : ℤ) :=
  Functor.whiskerLeft _ (rho P γ) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((pullPlus P).commShiftIso (1 : ℤ)).hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (pullPlus P) (rfShift F')

/-- Compatibility of `rho` with shift on the target side. -/
def rhoShiftR : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ F.rightDerivedFunctorPlus ⟶
    pullPlus P ⋙ F'.rightDerivedFunctorPlus ⋙ shiftFunctor (DerivedCategory.Plus D) (1 : ℤ) :=
  rfShift F ≫ Functor.whiskerRight (rho P γ) _ ≫ (Functor.associator _ _ _).hom

lemma rhoShift_eq : rhoShiftL P γ = rhoShiftR P γ := by
  apply (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙
    F.rightDerivedFunctorPlus).hom_ext_of_isLeftKanExtension (shiftUnit F)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, rhoShiftL, rhoShiftR,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

  rw [rfShift_fac_assoc, ← Functor.map_comp, rho_fac, rhoUnit_app]

  rw [shiftUnit_app, Category.assoc]
  have hρ := (rho P γ).naturality ((DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app K)
  simp only [Functor.comp_map] at hρ
  rw [reassoc_of% hρ, rho_fac_assoc, rhoUnit_app]
  have hpf := NatTrans.shift_app_comm (pullFactors P).inv (1 : ℤ) K
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hpf
  simp only [Category.assoc]
  rw [← F'.rightDerivedFunctorPlus.map_comp_assoc, ← F'.rightDerivedFunctorPlus.map_comp_assoc]
  simp only [Category.assoc]
  rw [← hpf, F'.rightDerivedFunctorPlus.map_comp_assoc, F'.rightDerivedFunctorPlus.map_comp_assoc]
  have hα := F'.rightDerivedFunctorPlusUnit.naturality
    ((P.mapHomotopyCategoryPlus.commShiftIso (1 : ℤ)).hom.app K)
  simp only [Functor.comp_map] at hα
  rw [← reassoc_of% hα, ← Category.assoc (F'.rightDerivedFunctorPlusUnit.app _), ← shiftUnit_app]
  erw [rfShift_naturality F' ((pullFactors P).inv.app K)]
  erw [rfShift_fac_assoc F' (P.mapHomotopyCategoryPlus.obj K)]
  have hγ := NatTrans.shift_app_comm (Functor.whiskerRight (gammaP P γ) DerivedCategory.Plus.Qh)
    (1 : ℤ) K
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app, Category.assoc] at hγ
  simp only [Functor.map_comp, Category.assoc] at hγ
  simp only [Fh, Functor.commShiftIso_comp_hom_app, Category.assoc, Functor.map_comp]
  rw [reassoc_of% hγ]

@[reassoc]
lemma rho_shift_app (K : DerivedCategory.Plus C) :
    (rho P γ).app (K⟦(1 : ℤ)⟧) ≫
        F'.rightDerivedFunctorPlus.map (((pullPlus P).commShiftIso (1 : ℤ)).hom.app K) ≫
          (rfShift F').app ((pullPlus P).obj K) =
      (rfShift F).app K ≫ ((rho P γ).app K)⟦(1 : ℤ)⟧' := by
  have h := NatTrans.congr_app (rhoShift_eq P γ) K
  simp only [rhoShiftL, rhoShiftR, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id] at h
  exact h

/-- The comparison `rho` evaluated on the image of a complex. -/
def rhoCx (L : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L) ⟶
      F'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (P.mapCochainComplexPlus.obj L)) :=
  (rho P γ).app (DerivedCategory.Plus.Q.obj L) ≫ F'.rightDerivedFunctorPlus.map (pullQIso P L).hom

@[reassoc]
lemma rhoCx_naturality {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ) ≫ rhoCx P γ L' =
      rhoCx P γ L ≫ F'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (P.mapCochainComplexPlus.map φ)) := by
  have h := (rho P γ).naturality (DerivedCategory.Plus.Q.map φ)
  simp only [Functor.comp_map] at h
  simp only [rhoCx, reassoc_of% h, Category.assoc, ← Functor.map_comp, pullQIso_naturality]

section SES

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ)
  [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

/-- First component of the comparison of triangles of a short exact sequence. -/
abbrev sesZeta₁ : (pullPlus P).obj (DerivedCategory.Plus.Q.obj (toPlus S n).X₁) ≅
    DerivedCategory.Plus.Q.obj
      (toPlus (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))) n).X₁ :=
  pullQIso P (toPlus S n).X₁

/-- Third component of the comparison of triangles of a short exact sequence. -/
abbrev sesZeta₃ : (pullPlus P).obj (DerivedCategory.Plus.Q.obj (toPlus S n).X₃) ≅
    DerivedCategory.Plus.Q.obj
      (toPlus (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))) n).X₃ :=
  pullQIso P (toPlus S n).X₃

omit [EnoughInjectives C] [EnoughInjectives C'] in
lemma pull_sesδ' :
    (sesZeta₃ P n).hom ≫ sesδ (shortExact_map P hS) n =
      (pullPlus P).map (sesδ hS n) ≫ ((pullPlus P).commShiftIso (1 : ℤ)).hom.app _ ≫
        ((sesZeta₁ P n).hom)⟦(1 : ℤ)⟧' :=
  pull_sesδ P hS n

/-- `rho` on the first term of a short exact sequence of complexes. -/
abbrev rhoSes₁ : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (toPlus S n).X₁) ⟶
    F'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
      (toPlus (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))) n).X₁) :=
  rhoCx P γ (toPlus S n).X₁

/-- `rho` on the middle term of a short exact sequence of complexes. -/
abbrev rhoSes₂ : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (toPlus S n).X₂) ⟶
    F'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
      (toPlus (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))) n).X₂) :=
  rhoCx P γ (toPlus S n).X₂

/-- `rho` on the third term of a short exact sequence of complexes. -/
abbrev rhoSes₃ : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (toPlus S n).X₃) ⟶
    F'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
      (toPlus (S.map (P.mapHomologicalComplex (ComplexShape.up ℤ))) n).X₃) :=
  rhoCx P γ (toPlus S n).X₃

/-- The morphism of derived triangles induced by `rho` for a short exact sequence of complexes. -/
def rhoTriangleMap : rfSesTriangle F hS n ⟶ rfSesTriangle F' (shortExact_map P hS) n :=
  Triangle.homMk _ _ (rhoSes₁ P γ n) (rhoSes₂ P γ n) (rhoSes₃ P γ n)
    (rhoCx_naturality P γ (toPlus S n).f) (rhoCx_naturality P γ (toPlus S n).g) (by
      change (F.rightDerivedFunctorPlus.map (sesδ hS n) ≫ (rfShift F).app _) ≫
          ((rho P γ).app _ ≫ F'.rightDerivedFunctorPlus.map (sesZeta₁ P n).hom)⟦(1 : ℤ)⟧' =
        ((rho P γ).app _ ≫ F'.rightDerivedFunctorPlus.map (sesZeta₃ P n).hom) ≫
          F'.rightDerivedFunctorPlus.map (sesδ (shortExact_map P hS) n) ≫ (rfShift F').app _
      simp only [Category.assoc]
      rw [← F'.rightDerivedFunctorPlus.map_comp_assoc (sesZeta₃ P n).hom, pull_sesδ' P hS n]
      simp only [Functor.map_comp, Category.assoc]
      have h := (rho P γ).naturality (sesδ hS n)
      simp only [Functor.comp_map] at h
      rw [reassoc_of% h.symm, rfShift_naturality F' (sesZeta₁ P n).hom, rho_shift_app_assoc])

end SES

end Rho

end WeilConjectures.TraceFormula.Additivity



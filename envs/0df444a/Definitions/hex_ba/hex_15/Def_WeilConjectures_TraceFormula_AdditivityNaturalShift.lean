-- Prove2me | Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift
-- name    : WeilConjectures_TraceFormula_AdditivityNaturalShift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:27.108187+00:00
-- url     : https://prove2.me/theorems/ba155a60-4864-5360-a493-e9bb5c678682
-- title:
--   Right derived functors on bounded-below derived categories commute with the shift
-- statement:
--   For an additive functor $F:C\to D$ with $C$ having enough injectives:
--   - `Fh F`: $F$ on homotopy categories followed by localization;
--   - `shiftUnit`, `rfShift`: the natural map $RF(K[1])\to RF(K)[1]$, obtained from the universal property of $RF$ as a left Kan extension (`isLeftKanExtension_unit`, `isLeftKanExtension_shiftUnit`, `rfShift_fac`, `rfShift_naturality`);
--   - `rfMapTriangle`: $RF$ applied to triangles, using `rfShift` on the third morphism;
--   - `isIso_unit_of_injective`: the unit of $RF$ is an isomorphism on bounded-below complexes of injectives.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_c7.Def_WeilConjectures_TraceFormula_AdditivityLongDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Right derived functors on bounded-below derived categories commute with the shift -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- `F` on bounded-below homotopy categories followed by localization to the derived category. -/
abbrev Fh : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus D :=
  F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

/-- Unit-level map used to define the shift comparison `rfShift`. -/
def shiftUnit : shiftFunctor (HomotopyCategory.Plus C) (1 : ℤ) ⋙ Fh F ⟶
    DerivedCategory.Plus.Qh ⋙ (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙
      F.rightDerivedFunctorPlus) :=
  (Functor.whiskerLeft (shiftFunctor (HomotopyCategory.Plus C) (1 : ℤ))
      F.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv) ≫
    Functor.whiskerRight (DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).symm.inv
      F.rightDerivedFunctorPlus ≫ (Functor.associator _ _ _).hom

lemma shiftUnit_app (K : HomotopyCategory.Plus C) :
    (shiftUnit F).app K = F.rightDerivedFunctorPlusUnit.app (K⟦(1 : ℤ)⟧) ≫
      F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app K) := by
  simp [shiftUnit]

/-- The right derived functor is a left Kan extension along its unit. Registered as an instance. -/
instance isLeftKanExtension_unit :
    F.rightDerivedFunctorPlus.IsLeftKanExtension F.rightDerivedFunctorPlusUnit :=
  Functor.IsRightDerivedFunctor.isLeftKanExtension _ _ (HomotopyCategory.Plus.quasiIso C)

/-- The shifted right derived functor is a left Kan extension along `shiftUnit`. Registered as an instance. -/
instance isLeftKanExtension_shiftUnit :
    (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ F.rightDerivedFunctorPlus).IsLeftKanExtension
      (shiftUnit F) := by
  have h1 := (Functor.isLeftKanExtension_iff_precomp F.rightDerivedFunctorPlus
    (shiftFunctor (HomotopyCategory.Plus C) (1 : ℤ)) F.rightDerivedFunctorPlusUnit).1 inferInstance
  exact (Functor.isLeftKanExtension_iff_postcomp₁ (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ))
    (DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).symm _).1 h1

/-- The natural map `RF(K⟦1⟧) ⟶ RF(K)⟦1⟧`. -/
def rfShift : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ F.rightDerivedFunctorPlus ⟶
    F.rightDerivedFunctorPlus ⋙ shiftFunctor (DerivedCategory.Plus D) (1 : ℤ) :=
  (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙
    F.rightDerivedFunctorPlus).descOfIsLeftKanExtension
    (shiftUnit F) _
    (((Fh F).commShiftIso (1 : ℤ)).hom ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫ (Functor.associator _ _ _).hom)

@[reassoc]
lemma rfShift_fac (K : HomotopyCategory.Plus C) :
    (shiftUnit F).app K ≫ (rfShift F).app (DerivedCategory.Plus.Qh.obj K) =
      ((Fh F).commShiftIso (1 : ℤ)).hom.app K ≫
        (F.rightDerivedFunctorPlusUnit.app K)⟦(1 : ℤ)⟧' := by
  have := (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙
    F.rightDerivedFunctorPlus).descOfIsLeftKanExtension_fac_app (shiftUnit F) _
    (((Fh F).commShiftIso (1 : ℤ)).hom ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫ (Functor.associator _ _ _).hom) K
  exact this.trans (by simp)

@[reassoc]
lemma rfShift_naturality {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlus.map (f⟦(1 : ℤ)⟧') ≫ (rfShift F).app L =
      (rfShift F).app K ≫ (F.rightDerivedFunctorPlus.map f)⟦(1 : ℤ)⟧' :=
  (rfShift F).naturality f

/-- The right derived functor applied to triangles of the bounded-below derived category. -/
@[simps]
def rfMapTriangle : Triangle (DerivedCategory.Plus C) ⥤ Triangle (DerivedCategory.Plus D) where
  obj T := Triangle.mk (F.rightDerivedFunctorPlus.map T.mor₁) (F.rightDerivedFunctorPlus.map T.mor₂)
    (F.rightDerivedFunctorPlus.map T.mor₃ ≫ (rfShift F).app T.obj₁)
  map {T T'} φ := Triangle.homMk _ _ (F.rightDerivedFunctorPlus.map φ.hom₁)
    (F.rightDerivedFunctorPlus.map φ.hom₂) (F.rightDerivedFunctorPlus.map φ.hom₃)
    ((F.rightDerivedFunctorPlus.map_comp _ _).symm.trans
      ((congrArg F.rightDerivedFunctorPlus.map φ.comm₁).trans
        (F.rightDerivedFunctorPlus.map_comp _ _)))
    ((F.rightDerivedFunctorPlus.map_comp _ _).symm.trans
      ((congrArg F.rightDerivedFunctorPlus.map φ.comm₂).trans
        (F.rightDerivedFunctorPlus.map_comp _ _)))
    (by
      change (F.rightDerivedFunctorPlus.map T.mor₃ ≫ (rfShift F).app T.obj₁) ≫
          (F.rightDerivedFunctorPlus.map φ.hom₁)⟦(1 : ℤ)⟧' =
        F.rightDerivedFunctorPlus.map φ.hom₃ ≫
          F.rightDerivedFunctorPlus.map T'.mor₃ ≫ (rfShift F).app T'.obj₁
      rw [Category.assoc, ← rfShift_naturality, ← Functor.map_comp_assoc, φ.comm₃,
        Functor.map_comp_assoc])
  map_id T := by apply Triangle.hom_ext <;> exact F.rightDerivedFunctorPlus.map_id _
  map_comp φ ψ := by apply Triangle.hom_ext <;> exact F.rightDerivedFunctorPlus.map_comp _ _

lemma isIso_unit_of_injective (M : CochainComplex.Plus C) (hM : ∀ n, Injective (M.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj M)) := by
  have : ∀ n : ℤ, Injective (M.obj.X n) := hM
  infer_instance

lemma isIso_unit_of_iso {X Y : HomotopyCategory.Plus C} (e : X ≅ Y)
    (h : IsIso (F.rightDerivedFunctorPlusUnit.app Y)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app X) := by
  let e' : Arrow.mk (F.rightDerivedFunctorPlusUnit.app X) ≅
      Arrow.mk (F.rightDerivedFunctorPlusUnit.app Y) :=
    Arrow.isoMk ((Fh F).mapIso e)
      ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).mapIso e)
      (F.rightDerivedFunctorPlusUnit.naturality e.hom)
  exact ((MorphismProperty.isomorphisms _).arrow_iso_iff e').2 h

theorem rfMapTriangle_Qh_distinguished (T : Triangle (HomotopyCategory.Plus C))
    (hT : T ∈ distTriang _)
    (h₁ : IsIso (F.rightDerivedFunctorPlusUnit.app T.obj₁))
    (h₂ : IsIso (F.rightDerivedFunctorPlusUnit.app T.obj₂))
    (h₃ : IsIso (F.rightDerivedFunctorPlusUnit.app T.obj₃)) :
    (rfMapTriangle F).obj (DerivedCategory.Plus.Qh.mapTriangle.obj T) ∈ distTriang _ := by
  refine isomorphic_distinguished _ ((Fh F).map_distinguished T hT) _ ?_
  refine (Triangle.isoMk _ _ (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app T.obj₁) h₁)
    (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app T.obj₂) h₂)
    (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app T.obj₃) h₃) ?_ ?_ ?_).symm
  · exact F.rightDerivedFunctorPlusUnit.naturality T.mor₁
  · exact F.rightDerivedFunctorPlusUnit.naturality T.mor₂
  · change ((Fh F).map T.mor₃ ≫ ((Fh F).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (F.rightDerivedFunctorPlusUnit.app T.obj₁)⟦(1 : ℤ)⟧' =
      F.rightDerivedFunctorPlusUnit.app T.obj₃ ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map T.mor₃ ≫
          (DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (rfShift F).app (DerivedCategory.Plus.Qh.obj T.obj₁)
    have hn := F.rightDerivedFunctorPlusUnit.naturality T.mor₃
    dsimp only [Functor.comp_map] at hn
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hn]
    simp only [Category.assoc]
    change (Fh F).map T.mor₃ ≫ _ = (Fh F).map T.mor₃ ≫ _
    congr 1
    rw [← Category.assoc, ← shiftUnit_app, rfShift_fac]

theorem exists_acyclic_model (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _) :
    ∃ (T' : Triangle (HomotopyCategory.Plus C)) (_ : T' ∈ distTriang _)
      (_ : IsIso (F.rightDerivedFunctorPlusUnit.app T'.obj₁))
      (_ : IsIso (F.rightDerivedFunctorPlusUnit.app T'.obj₂))
      (_ : IsIso (F.rightDerivedFunctorPlusUnit.app T'.obj₃)),
        Nonempty (T ≅ DerivedCategory.Plus.Qh.mapTriangle.obj T') := by
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ := exists_injective_plus T.obj₁
  obtain ⟨M₂, hM₂, ⟨e₂⟩⟩ := exists_injective_plus T.obj₂
  obtain ⟨β, hβ⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    ((HomotopyCategory.Plus.quotient C).obj M₁) ((HomotopyCategory.Plus.quotient C).obj M₂)
    (isKInjective_plus M₂ hM₂)).2 (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.Plus.quotient C).map_surjective β
  obtain ⟨Z, g, h, hT'⟩ := distinguished_cocone_triangle ((HomotopyCategory.Plus.quotient C).map φ)
  have hZ : Nonempty (Z ≅ (HomotopyCategory.Plus.quotient C).obj (conePlus φ)) := by
    have h1 := (HomotopyCategory.Plus.ι C).map_distinguished _ hT'
    have h2 := HomotopyCategory.mappingCone_triangleh_distinguished φ.hom
    obtain ⟨e, -⟩ := exists_iso_of_arrow_iso _ _ h1 h2 (Iso.refl _)
    exact ⟨(HomotopyCategory.Plus.fullyFaithfulι C).preimageIso (Triangle.π₃.mapIso e)⟩
  obtain ⟨eZ⟩ := hZ
  refine ⟨_, hT', isIso_unit_of_injective F M₁ hM₁, isIso_unit_of_injective F M₂ hM₂,
    isIso_unit_of_iso F eZ (isIso_unit_of_injective F _ (conePlus_injective φ hM₁ hM₂)),
    ⟨isoTriangleOfIso₁₂ _ _ hT (DerivedCategory.Plus.Qh.map_distinguished _ hT') e₁.symm e₂.symm
      ?_⟩⟩
  change T.mor₁ ≫ e₂.inv = e₁.inv ≫
    DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ)
  rw [hβ]
  exact (Iso.inv_hom_id_assoc e₁ _).symm

theorem rfMapTriangle_distinguished (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang _) : (rfMapTriangle F).obj T ∈ distTriang _ := by
  obtain ⟨T', hT', h₁, h₂, h₃, ⟨e⟩⟩ := exists_acyclic_model F T hT
  exact isomorphic_distinguished _ (rfMapTriangle_Qh_distinguished F T' hT' h₁ h₂ h₃) _
    ((rfMapTriangle F).mapIso e)

end General

end WeilConjectures.TraceFormula.Additivity



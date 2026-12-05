-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.map_eCl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:26.501913+00:00
-- url     : https://prove2.me/submissions/d40fbd95-620d-4d87-9d82-a7e4442b4a4b

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.map_eCl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

universe w w' u u' v v'

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

set_option backward.isDefEq.respectTransparency false in
/-- Exact functors on Ext classes, derived version -/
theorem _root_.solution {X Y : C} {I : CochainComplex C ℤ}
    (ι : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [IsIso (Q.map ι)] {I' : CochainComplex D ℤ}
    (ι' : (CochainComplex.singleFunctor D 0).obj (G.obj Y) ⟶ I')
    [IsIso (Q.map ι')] (φ : (G.mapHomologicalComplex _).obj I ⟶ I')
    (hφ : (G.mapCochainComplexSingleFunctor 0).inv.app Y ≫
      (G.mapHomologicalComplex _).map ι ≫ φ = ι')
    {n : ℤ} (u : (CochainComplex.singleFunctor C 0).obj X ⟶ I⟦n⟧) :
    (ShiftedHom.mk₀ _ rfl ((G.mapDerivedCategorySingleFunctor 0).inv.app X)).comp
      (((eCl ι u).map G.mapDerivedCategory).comp
        (.mk₀ _ rfl ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)) (zero_add _)) (add_zero _) =
      eCl ι' ((G.mapCochainComplexSingleFunctor 0).inv.app X ≫
        (G.mapHomologicalComplex _).map u ≫
        ((G.mapHomologicalComplex _).commShiftIso n).hom.app I ≫ φ⟦n⟧') := by
  have hu : (ShiftedHom.map u Q).map G.mapDerivedCategory =
      (ShiftedHom.mk₀ _ rfl (G.mapDerivedCategoryFactors.hom.app _)).comp
        (((ShiftedHom.map u (G.mapHomologicalComplex _)).map Q).comp
          (ShiftedHom.mk₀ _ rfl (G.mapDerivedCategoryFactors.inv.app _)) (zero_add _))
        (add_zero _) := by
    rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
    exact (ShiftedHom.map_naturality_2 u G.mapDerivedCategoryFactors).symm
  simp only [eCl, ShiftedHom.map_comp, ShiftedHom.map_mk₀, hu]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map, Functor.map_comp,
    Category.assoc]
  have h1 : ∀ (Z : C), (singleFunctorIsoCompQ C 0).hom.app Z = 𝟙 _ := fun Z ↦ by
    simp [singleFunctorIsoCompQ]
  have h2 : ∀ (Z : C), (singleFunctorIsoCompQ C 0).inv.app Z = 𝟙 _ := fun Z ↦ by
    simp [singleFunctorIsoCompQ]; rfl
  have h3 : ∀ (Z : D), (singleFunctorIsoCompQ D 0).hom.app Z = 𝟙 _ := fun Z ↦ by
    simp [singleFunctorIsoCompQ]
  have h4 : ∀ (Z : D), (singleFunctorIsoCompQ D 0).inv.app Z = 𝟙 _ := fun Z ↦ by
    simp [singleFunctorIsoCompQ]; rfl
  simp only [h1, h2, h3, h4]
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  have hA := G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app X
  erw [reassoc_of% hA]
  congr 1; congr 1; congr 1

  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let e := G.mapDerivedCategoryFactors
  have W : e.inv.app I ≫ G.mapDerivedCategory.map (inv (Q.map ι)) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app Y = Q.map φ ≫ inv (Q.map ι') := by
    have hn : Q.map (Gc.map ι) = e.inv.app _ ≫ G.mapDerivedCategory.map (Q.map ι) ≫ e.hom.app I :=
      (NatIso.naturality_1 e ι).symm
    have : IsIso (Q.map (Gc.map ι)) := by rw [hn]; infer_instance
    have hB := G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app Y
    have hφ' : Gc.map ι ≫ φ = (G.mapCochainComplexSingleFunctor 0).hom.app Y ≫ ι' := by
      rw [← hφ, Iso.hom_inv_id_app_assoc]
    have r : Q.map (Gc.map ι) ≫ Q.map φ ≫ inv (Q.map ι') =
        Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app Y) := by
      rw [← Category.assoc, ← Q.map_comp, hφ', Q.map_comp, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have l : Q.map (Gc.map ι) ≫ e.inv.app I =
        e.inv.app _ ≫ G.mapDerivedCategory.map (Q.map ι) := e.inv.naturality ι
    rw [← cancel_epi (Q.map (Gc.map ι)), r]
    erw [reassoc_of% l]
    erw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact hB
  have W' := congrArg (fun k ↦ (CategoryTheory.shiftFunctor (DerivedCategory D) n).map k) W
  simp only [Functor.map_comp] at W'
  erw [Functor.commShiftIso_hom_naturality_assoc, ← W']

section Extend

variable {ι ι' : Type*}
  {c : ComplexShape ι}
  {c' : ComplexShape ι'}
  (e : c.Embedding c')

end Extend

section ExtMk

variable {Y : C}

end ExtMk

end WeilConjectures.TraceFormula.Proj
end

end

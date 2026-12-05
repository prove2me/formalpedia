-- Prove2me | Definitions.hex_95.hex_ef.Def_WeilConjectures_TraceFormula_AdditivityTriangle
-- name    : WeilConjectures_TraceFormula_AdditivityTriangle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:46:58.332266+00:00
-- url     : https://prove2.me/theorems/95efd3c9-d359-55b2-abfa-42d60a7832e3
-- title:
--   An exact functor sends the triangle of a short exact sequence of complexes to the triangle of its image
-- statement:
--   Let $F:\mathcal C_1\to\mathcal C_2$ be an exact functor between abelian categories with derived categories and $S$ a short exact sequence of cochain complexes indexed by $\mathbb Z$. Then $F(S)$ is short exact, and `mapTriangleOfSESIso` is an isomorphism between the image under $D(F)$ of the distinguished triangle of $S$ (Mathlib's `triangleOfSES`) and the triangle of $F(S)$, whose three components are the canonical isomorphisms $D(F)(Q(S_i))\cong Q(F(S_i))$; the connecting maps correspond.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An exact functor sends the triangle of a short exact sequence of complexes to the triangle of its image -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Category Pretriangulated CochainComplex

namespace WeilConjectures.TraceFormula.Additivity

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
set_option backward.isDefEq.respectTransparency false in
lemma map_descShortComplex_aux (S : ShortComplex (CochainComplex C₁ ℤ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.descShortComplex S) =
      (mappingCone.mapHomologicalComplexIso S.f F).hom ≫
        mappingCone.desc ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map S.f) 0
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map S.g)
          (by simp [← Functor.map_comp]) := by
  ext n
  rw [HomologicalComplex.comp_f]
  simp only [mappingCone.mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq S.f F n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc,
    mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f, HomComplex.Cochain.zero_v, comp_zero,
    zero_add]
  conv_lhs => rw [Functor.mapHomologicalComplex_map_f, ← Category.id_comp
    ((mappingCone.descShortComplex S).f n), ← mappingCone.id_X S.f n (n + 1) rfl]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc,
    mappingCone.inl_v_descShortComplex_f, mappingCone.inr_f_descShortComplex_f, comp_zero,
    zero_add, F.map_comp]
  rfl

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in

lemma map_descShortComplex (S : ShortComplex (CochainComplex C₁ ℤ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.descShortComplex S) =
      (mappingCone.mapHomologicalComplexIso S.f F).hom ≫
        mappingCone.descShortComplex (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  map_descShortComplex_aux F S

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] in

lemma shortExact_map {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact S |>.1 hS q).map_of_exact F

lemma map_triangleOfSESδ {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    F.mapDerivedCategory.map (DerivedCategory.triangleOfSESδ hS) ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj S.X₁) ≫
        (F.mapDerivedCategoryFactors.hom.app S.X₁)⟦(1 : ℤ)⟧' =
      F.mapDerivedCategoryFactors.hom.app S.X₃ ≫
        DerivedCategory.triangleOfSESδ (shortExact_map F hS) := by
  have := mappingCone.quasiIso_descShortComplex hS
  have := mappingCone.quasiIso_descShortComplex (shortExact_map F hS)
  have hcs : F.mapDerivedCategory.map
      ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
      (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj S.X₁) ≫
        (F.mapDerivedCategoryFactors.hom.app S.X₁)⟦(1 : ℤ)⟧' =
      F.mapDerivedCategoryFactors.hom.app (S.X₁⟦(1 : ℤ)⟧) ≫
        DerivedCategory.Q.map
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.X₁) := by
    have h := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom (1 : ℤ) S.X₁
    rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h
    simpa only [Category.assoc] using h
  have : IsIso (DerivedCategory.Q.map (mappingCone.descShortComplex S)) :=
    by rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
  apply (cancel_epi (F.mapDerivedCategory.map
    (DerivedCategory.Q.map (mappingCone.descShortComplex S)))).1
  have e₁ := DerivedCategory.descShortComplex_triangleOfSESδ hS
  have e₂ := DerivedCategory.descShortComplex_triangleOfSESδ (shortExact_map F hS)
  rw [← F.mapDerivedCategory.map_comp_assoc, e₁, F.mapDerivedCategory.map_comp_assoc, hcs]
  erw [F.mapDerivedCategoryFactors_hom_naturality_assoc]
  rw [← Functor.map_comp_assoc]
  erw [mappingCone.map_δ]
  erw [F.mapDerivedCategoryFactors_hom_naturality_assoc (mappingCone.descShortComplex S)]
  rw [map_descShortComplex F S]
  congr 1
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e₂]

  rfl

set_option backward.isDefEq.respectTransparency false in

/-- The image under `D(F)` of the triangle of a short exact sequence `S` is the triangle of `F(S)`. -/
def mapTriangleOfSESIso {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    F.mapDerivedCategory.mapTriangle.obj (DerivedCategory.triangleOfSES hS) ≅
      DerivedCategory.triangleOfSES (shortExact_map F hS) :=
  Triangle.isoMk _ _ (F.mapDerivedCategoryFactors.app S.X₁)
    (F.mapDerivedCategoryFactors.app S.X₂) (F.mapDerivedCategoryFactors.app S.X₃)
    (F.mapDerivedCategoryFactors_hom_naturality S.f)
    (F.mapDerivedCategoryFactors_hom_naturality S.g) (by
      have h := map_triangleOfSESδ F hS
      rw [← Category.assoc] at h
      exact h)

@[simp]
lemma mapTriangleOfSESIso_hom₁ {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    (mapTriangleOfSESIso F hS).hom.hom₁ = F.mapDerivedCategoryFactors.hom.app S.X₁ := rfl

@[simp]
lemma mapTriangleOfSESIso_hom₂ {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    (mapTriangleOfSESIso F hS).hom.hom₂ = F.mapDerivedCategoryFactors.hom.app S.X₂ := rfl

@[simp]
lemma mapTriangleOfSESIso_hom₃ {S : ShortComplex (CochainComplex C₁ ℤ)} (hS : S.ShortExact) :
    (mapTriangleOfSESIso F hS).hom.hom₃ = F.mapDerivedCategoryFactors.hom.app S.X₃ := rfl

end WeilConjectures.TraceFormula.Additivity



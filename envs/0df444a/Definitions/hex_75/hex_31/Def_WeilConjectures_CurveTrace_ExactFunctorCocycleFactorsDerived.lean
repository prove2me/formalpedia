-- Prove2me | Definitions.hex_75.hex_31.Def_WeilConjectures_CurveTrace_ExactFunctorCocycleFactorsDerived
-- name    : WeilConjectures_CurveTrace_ExactFunctorCocycleFactorsDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:32.242459+00:00
-- url     : https://prove2.me/theorems/7531a773-32c7-5002-98d6-6df97a176b47
-- title:
--   Ext classes under an exact functor: single-object and cocycle factors
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact functor between abelian categories with derived categories. For an object $X$ and a cochain complex $I$, an Ext class $c$ from $X$ (placed in degree $0$) to $I$ of degree $n$ is sent by $F$ to the class obtained by first identifying $F(X[0])$ with $F(X)[0]$ in $D(\mathcal D)$ and then applying $F$ to the complex $I$ (`exactFunctorSingleFactor_inv`, `exactFunctorCocycle_derived_factor`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Theorems.hex_0d.hex_76.Thm_WeilConjectures_CurveTrace_exactFunctorSingleFactor_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext classes under an exact functor: single-object and cocycle factors -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem exactFunctorSingleFactor_inv (X : C) :
    (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
        F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X) =
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
          F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj X) := by
  apply (cancel_epi ((F.mapDerivedCategorySingleFunctor 0).hom.app X)).1
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp, exactFunctorSingleFactor_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  change F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X) =
    F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X) ≫
      F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj X) ≫
      (DerivedCategory.Q.mapIso ((F.mapCochainComplexSingleFunctor 0).app X)).hom ≫
      (DerivedCategory.Q.mapIso ((F.mapCochainComplexSingleFunctor 0).app X)).inv ≫
      F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj X)
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id]

theorem exactFunctorCocycle_derived_factor {X : C} {I : CochainComplex C ℤ} {n : ℤ}
    (c : ShiftedHom ((CochainComplex.singleFunctor C 0).obj X) I n) :
    (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ShiftedHom.map (ShiftedHom.map c (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q =
      (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
        F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X) ≫
        ShiftedHom.map (ShiftedHom.map c DerivedCategory.Q) F.mapDerivedCategory ≫
          (F.mapDerivedCategoryFactors.hom.app I)⟦n⟧' := by
  have hn := ShiftedHom.map_naturality_1 c F.mapDerivedCategoryFactors
  simp only [ShiftedHom.comp_map, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at hn
  rw [← Category.assoc ((F.mapDerivedCategorySingleFunctor 0).inv.app X), exactFunctorSingleFactor_inv]
  simp only [Category.assoc]
  rw [hn]

end WeilConjectures.CurveTrace



-- Prove2me | Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
-- name    : WeilConjectures_CurveTrace_ExactFunctorCocycle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T20:59:42.849305+00:00
-- url     : https://prove2.me/theorems/4836448a-cada-59f9-b7e6-57d0805119b9
-- title:
--   Transport of a cocycle into an injective resolution along an exact functor preserving injectives
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact additive functor (preserving finite limits and colimits) between abelian categories with derived categories that preserves injective objects, $Y\to R^\bullet$ an injective resolution, and $x$ a cocycle of degree $n\ge0$ from $X[0]$ to $R^\bullet$.
--
--   - The cocycle of degree $n$ from $F(X)[0]$ to the injective resolution $F(R^\bullet)$ of $F(Y)$ (`InjectiveFunctorResolution`) obtained by applying $F$ to $x$ and composing with the canonical isomorphisms.
--   - Its image in $D(\mathcal D)$, followed by the comparison isomorphism of complexes, equals the image of $F(x)$ preceded by the canonical isomorphism $F(X)[0]\cong F(X[0])$.
--
--   The second statement carries the hypothesis that $\mathcal C$ has a derived category (a section variable), which it does not use.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of a cocycle into an injective resolution along an exact functor preserving injectives -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects] {X Y : C} (R : InjectiveResolution Y) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

/-- The cocycle into the mapped injective resolution of `F.obj Y` obtained by applying `F` to a cocycle into `R`. -/
def exactMappedResolutionCocycle :
    Cocycle ((singleFunctor D 0).obj (F.obj X)) (exactMappedInjectiveResolution F R).cochainComplex n :=
  Cocycle.equivHomShift
    ((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        (exactMappedInjectiveResolutionCochainIso F R).inv⟦(n : ℤ)⟧')

theorem exactMappedResolutionCocycle_localization :
    ShiftedHom.map (Cocycle.equivHomShift.symm (exactMappedResolutionCocycle F R x)) DerivedCategory.Q ≫
        (DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom)⟦(n : ℤ)⟧' =
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ShiftedHom.map
          (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
          DerivedCategory.Q := by
  simp only [exactMappedResolutionCocycle, AddEquiv.symm_apply_apply]
  rw [shifted_map_precomp, shifted_map_postcomp]
  simp only [Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

end WeilConjectures.CurveTrace



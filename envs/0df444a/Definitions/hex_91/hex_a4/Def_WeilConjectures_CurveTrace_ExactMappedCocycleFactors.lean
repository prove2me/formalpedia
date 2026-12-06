-- Prove2me | Definitions.hex_91.hex_a4.Def_WeilConjectures_CurveTrace_ExactMappedCocycleFactors
-- name    : WeilConjectures_CurveTrace_ExactMappedCocycleFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T04:01:15.721146+00:00
-- url     : https://prove2.me/theorems/91a45284-af65-462c-8a4e-c220cc34b932
-- title:
--   The cocycle transported along an exact functor preserving injectives, written through the image of the cocycle and the comparison isomorphisms
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories with derived categories, preserving finite limits, finite colimits and injective objects, $Y\to R^\bullet$ an injective resolution and $x$ a cocycle of degree $n$ from $X[0]$ to $R^\bullet$. The transported cocycle of `ExactFunctorCocycle` (from $F(X)[0]$ to the injective resolution $F(R^\bullet)$ of $F(Y)$) equals $F(x)$, the image cocycle of `CocycleFunctorMap`, precomposed with the inverse of $F(X[0])\cong F(X)[0]$ and postcomposed with the inverse of the comparison $F(R^\bullet)\cong$ (complex of the mapped resolution) of `InjectiveFunctorResolution`.
--
--   The hypotheses that $\mathcal C$ and $\mathcal D$ have derived categories come from the definition of the transported cocycle; the statement itself does not use them.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The cocycle transported along an exact functor preserving injectives, written through the image of the cocycle and the comparison isomorphisms -/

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

theorem exactMappedResolutionCocycle_factor :
    exactMappedResolutionCocycle F R x =
      ((cocycleFunctorMap F x).precomp ((F.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp
        (exactMappedInjectiveResolutionCochainIso F R).inv := by
  apply Cocycle.equivHomShift.symm.injective
  simp only [exactMappedResolutionCocycle, AddEquiv.symm_apply_apply,
    Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    cocycleFunctorMap_shift, Category.assoc]

end WeilConjectures.CurveTrace



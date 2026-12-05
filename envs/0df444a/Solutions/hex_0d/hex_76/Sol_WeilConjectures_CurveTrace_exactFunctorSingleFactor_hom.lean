-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exactFunctorSingleFactor_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:47:44.746528+00:00
-- url     : https://prove2.me/submissions/c6784d6c-85c1-46a1-ae88-b65639971f2e

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exactFunctorSingleFactor_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The derived functor of an exact functor on objects in degree 0, written through the factorization isomorphisms -/
theorem _root_.solution (Y : C) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y =
      F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y) ≫
        F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj Y) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Y) ≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app (F.obj Y) := by
  simp [Functor.mapDerivedCategorySingleFunctor, Functor.mapCochainComplexSingleFunctor,
    Category.assoc]

variable [F.PreservesInjectiveObjects] {Y : C} (R : InjectiveResolution Y)

end WeilConjectures.CurveTrace
end

end

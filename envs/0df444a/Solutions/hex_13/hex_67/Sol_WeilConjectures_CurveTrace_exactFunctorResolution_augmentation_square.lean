-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exactFunctorResolution_augmentation_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:37.803692+00:00
-- url     : https://prove2.me/submissions/e23d3b57-7794-4da7-ae3c-e939248aa9d5

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Theorems.hex_0d.hex_76.Thm_WeilConjectures_CurveTrace_exactFunctorSingleFactor_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exactFunctorResolution_augmentation_square`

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

variable [F.PreservesInjectiveObjects] {Y : C} (R : InjectiveResolution Y)

/-- An exact functor preserving injectives commutes with augmentations of injective resolutions in the derived category -/
theorem _root_.solution :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι' ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom =
    F.mapDerivedCategory.map
        ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι') ≫
      F.mapDerivedCategoryFactors.hom.app R.cochainComplex := by
  rw [exactFunctorSingleFactor_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp (self := DerivedCategory.Q)
      (f := (exactMappedInjectiveResolution F R).ι')
      (g := (exactMappedInjectiveResolutionCochainIso F R).hom),
    exactMappedInjectiveResolution_augmentation,
    Functor.map_comp]
  change F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y) ≫
    F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj Y) ≫
    (DerivedCategory.Q.mapIso ((F.mapCochainComplexSingleFunctor 0).app Y)).hom ≫
    (DerivedCategory.Q.mapIso ((F.mapCochainComplexSingleFunctor 0).app Y)).inv ≫
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.ι') = _
  rw [Iso.hom_inv_id_assoc]
  rw [← F.mapDerivedCategoryFactors_hom_naturality]
  simp only [Functor.map_comp, Category.assoc]

end WeilConjectures.CurveTrace
end

end

-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ext_mapExactFunctor_eq_resolutionCocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:58:20.789793+00:00
-- url     : https://prove2.me/submissions/4bb8534c-58fd-42cf-9e61-e5691f82131f

import Mathlib
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Theorems.hex_ad.hex_59.Thm_WeilConjectures_CurveTrace_mappedExtResolution_presentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ext_mapExactFunctor_eq_resolutionCocycle`

The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR) and Section 13.18 (Tag 013G). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w w' u u' v v' t t'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D] [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects] {X Y : C} (R : InjectiveResolution Y) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

/-- **`F` on Ext, computed on resolutions** (Stacks 06XR): the class of a resolution cocycle `x` is sent by `F` to the
class of the mapped cocycle in the mapped injective resolution. -/
theorem _root_.solution :
    (R.extEquivCohomologyClass.symm (.mk x)).mapExactFunctor F =
      (exactMappedInjectiveResolution F R).extEquivCohomologyClass.symm
        (.mk (exactMappedResolutionCocycle F R x)) := by
  apply Ext.ext
  let a := (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
    DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι'
  let b := DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom
  haveI : IsIso a := by dsimp [a]; infer_instance
  haveI : IsIso b := by dsimp [b]; infer_instance
  apply (cancel_mono ((a ≫ b)⟦(n : ℤ)⟧')).1
  have hr := extResolutionCocycle_presentation
    (exactMappedInjectiveResolution F R) (exactMappedResolutionCocycle F R x)
  calc
    _ = (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ShiftedHom.map
          (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
          DerivedCategory.Q := by
      simpa only [a, b, Category.assoc] using mappedExtResolution_presentation F R x
    _ = (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        ShiftedHom.map (Cocycle.equivHomShift.symm (exactMappedResolutionCocycle F R x)) DerivedCategory.Q ≫
          b⟦(n : ℤ)⟧' := by
      dsimp only [b]
      rw [exactMappedResolutionCocycle_localization]
    _ = ((exactMappedInjectiveResolution F R).extEquivCohomologyClass.symm
          (.mk (exactMappedResolutionCocycle F R x))).hom ≫ (a ≫ b)⟦(n : ℤ)⟧' := by
      rw [← Category.assoc, ← hr]
      simp only [a, CategoryTheory.Functor.map_comp, Category.assoc]

end WeilConjectures.CurveTrace

-- Prove2me | solution 1 for WeilConjectures.CurveTrace.extResolutionCocycle_postcomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:45:26.995009+00:00
-- url     : https://prove2.me/submissions/844adea6-af0f-4781-a0d1-75f57cfe6fc3

import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.extResolutionCocycle_postcomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  {X A B : C} (R : InjectiveResolution A) (S : InjectiveResolution B)
  {a : A ⟶ B} (φ : InjectiveResolution.Hom R S a) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

/-- Composition of Ext classes computed by injective resolutions and a map of resolutions -/
theorem _root_.solution :
    (R.extEquivCohomologyClass.symm (.mk x)).comp (Ext.mk₀ a) (add_zero n) =
      S.extEquivCohomologyClass.symm (.mk (x.postcomp φ.hom')) := by
  have hAug : (DerivedCategory.singleFunctor C 0).map a ≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app B ≫ DerivedCategory.Q.map S.ι') =
    ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app A ≫ DerivedCategory.Q.map R.ι') ≫
      DerivedCategory.Q.map φ.hom' := by
    rw [← Category.assoc, (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality a]
    simp only [Functor.comp_map, Category.assoc]
    rw [← Functor.map_comp, ← φ.ι'_comp_hom', Functor.map_comp]
  apply Ext.ext
  apply (cancel_mono
    (((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app B ≫ DerivedCategory.Q.map S.ι')⟦(n : ℤ)⟧')).1
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  rw [Category.assoc, ← Functor.map_comp (self := CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ))
    (f := (DerivedCategory.singleFunctor C 0).map a)
    (g := (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app B ≫ DerivedCategory.Q.map S.ι'),
    hAug, Functor.map_comp, ← Category.assoc, extResolutionCocycle_presentation R x,
    extResolutionCocycle_presentation S (x.postcomp φ.hom'),
    Cocycle.equivHomShift_symm_postcomp, shifted_map_postcomp]
  simp only [Category.assoc]

end WeilConjectures.CurveTrace
end

end

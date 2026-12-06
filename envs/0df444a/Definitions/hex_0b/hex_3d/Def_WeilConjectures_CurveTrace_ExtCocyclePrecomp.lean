-- Prove2me | Definitions.hex_0b.hex_3d.Def_WeilConjectures_CurveTrace_ExtCocyclePrecomp
-- name    : WeilConjectures_CurveTrace_ExtCocyclePrecomp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:03.982292+00:00
-- url     : https://prove2.me/theorems/0b3d8b36-ebf9-4eba-81ca-a58896e357ba
-- title:
--   Precomposition of an Ext class given by a cocycle into an injective resolution
-- statement:
--   Let $\mathcal C$ be an abelian category with Ext groups and a derived category, $Y\to R^\bullet$ an injective resolution, $x$ a cocycle of degree $n\ge0$ from $X[0]$ to $R^\bullet$, and $f:X'\to X$. The class in $\mathrm{Ext}^n(X',Y)$ of the precomposed cocycle $x\circ f[0]$ is the product of $f\in\mathrm{Ext}^0(X',X)$ with the class of $x$ in $\mathrm{Ext}^n(X,Y)$.
--
--   **Formalization Note.** Classes are taken through Mathlib's `InjectiveResolution.extEquivCohomologyClass`; the product is `Ext.comp` with `Ext.mk₀ f`. Ext groups live in `Type w`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Precomposition of an Ext class given by a cocycle into an injective resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  {X X' Y : C} (R : InjectiveResolution Y) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n) (f : X' ⟶ X)

theorem extResolutionCocycle_precomp :
    (Ext.mk₀ f).comp (R.extEquivCohomologyClass.symm (.mk x)) (zero_add n) =
      R.extEquivCohomologyClass.symm (.mk (x.precomp ((singleFunctor C 0).map f))) := by
  apply Ext.ext
  apply (cancel_mono
    (((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι')⟦(n : ℤ)⟧')).1
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Category.assoc]
  rw [extResolutionCocycle_presentation R x,
    extResolutionCocycle_presentation R (x.precomp ((singleFunctor C 0).map f)),
    Cocycle.equivHomShift_symm_precomp, shifted_map_precomp]
  rw [← Category.assoc, (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality f]
  simp only [Functor.comp_map, Category.assoc]

end WeilConjectures.CurveTrace



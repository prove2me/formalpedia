-- Prove2me | Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
-- name    : WeilConjectures_CurveTrace_ExtResolutionPresentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:51.075398+00:00
-- url     : https://prove2.me/theorems/e2b81def-fac0-4a9b-a777-46e43af64765
-- title:
--   An Ext class given by a cocycle into an injective resolution, read in the derived category
-- statement:
--   Let $\mathcal C$ be an abelian category with Ext groups and a derived category, $X,Y$ objects, $Y\to R^\bullet$ an injective resolution and $x$ a cocycle of degree $n\ge0$ in the Hom complex from $X[0]$ to $R^\bullet$.
--
--   Let $\xi\in\mathrm{Ext}^n(X,Y)$ be the class corresponding to $[x]$ under the identification of $\mathrm{Ext}^n(X,Y)$ with the cohomology of that Hom complex. Then, as morphisms $X[0]\to R^\bullet[n]$ in $D(\mathcal C)$,
--   $$\xi\ \text{followed by}\ \big(Y[0]\xrightarrow{\ \sim\ }R^\bullet\big)[n]\;=\;\big(X[0]\cong Q(X[0])\big)\ \text{followed by}\ Q(x),$$
--   where $Q(x)$ is the image of the morphism of complexes $X[0]\to R^\bullet[n]$ attached to $x$, and the isomorphisms $X[0]\cong Q(X[0])$, $Y[0]\cong Q(Y[0])$ are the canonical ones.
--
--   **Formalization Note.** Universes: $\mathcal C$ in `Type u` with morphisms in `Type v`, Ext groups in `Type w`. The identification is Mathlib's `InjectiveResolution.extEquivCohomologyClass`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An Ext class given by a cocycle into an injective resolution, read in the derived category -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasDerivedCategory C] {X Y : C} (R : InjectiveResolution Y) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

theorem extResolutionCocycle_presentation :
    (R.extEquivCohomologyClass.symm (.mk x)).hom ≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫
        DerivedCategory.Q.map R.ι')⟦(n : ℤ)⟧' =
    (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q := by
  rw [InjectiveResolution.extEquivCohomologyClass_symm_mk_hom]
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end WeilConjectures.CurveTrace



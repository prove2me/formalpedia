-- Prove2me | Definitions.hex_03.hex_6b.Def_WeilConjectures_CurveTrace_PerfectFunctorCoefficientQuotients
-- name    : WeilConjectures_CurveTrace_PerfectFunctorCoefficientQuotients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:50.235227+00:00
-- url     : https://prove2.me/theorems/036b4870-5a2c-54c2-985f-c7e287e7546d
-- title:
--   A right exact additive functor commutes with reduction modulo an integer
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories preserving finite colimits, $A$ an object and $m\in\mathbb N$. `functorCoefficientQuotientIso`: $F(\operatorname{coker}(m:A\to A))\cong\operatorname{coker}(m:F(A)\to F(A))$, compatibly with the projections.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A right exact additive functor commutes with reduction modulo an integer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (A : C) (m : ℕ)

/-- `F (coker (m • 𝟙 A)) ≅ coker (m • 𝟙 (F A))` for an additive functor preserving finite colimits. -/
def functorCoefficientQuotientIso :
    F.obj (cokernel (m • 𝟙 A)) ≅ cokernel (m • 𝟙 (F.obj A)) :=
  PreservesCokernel.iso F (m • 𝟙 A) ≪≫
    cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp,
        Functor.map_nsmul, CategoryTheory.Functor.map_id])

theorem functorCoefficientQuotientIso_projection :
    F.map (cokernel.π (m • 𝟙 A)) ≫ (functorCoefficientQuotientIso F A m).hom =
      cokernel.π (m • 𝟙 (F.obj A)) := by
  simp only [functorCoefficientQuotientIso, Iso.trans_hom,
    PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, Iso.refl_hom,
    cokernel.π_desc, Category.id_comp]

end WeilConjectures.CurveTrace



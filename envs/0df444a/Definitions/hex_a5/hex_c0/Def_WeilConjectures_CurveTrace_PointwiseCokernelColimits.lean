-- Prove2me | Definitions.hex_a5.hex_c0.Def_WeilConjectures_CurveTrace_PointwiseCokernelColimits
-- name    : WeilConjectures_CurveTrace_PointwiseCokernelColimits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.557693+00:00
-- url     : https://prove2.me/theorems/a5c0c6f0-227c-4fb2-93a7-cd09e97ed2bb
-- title:
--   The pointwise cokernel of a natural transformation preserves finite colimits
-- statement:
--   Let $\mathcal C$ be a category, $\mathcal D$ an abelian category and $\alpha:F\to G$ a natural transformation of functors $\mathcal C\to\mathcal D$.
--
--   - The diagram functor $X\mapsto(\alpha_X,0):F(X)\rightrightarrows G(X)$, from $\mathcal C$ to parallel pairs in $\mathcal D$.
--   - If $F$ and $G$ preserve finite colimits, so does this diagram functor (registered as an instance), and so does its composite with the colimit functor, that is, the functor $X\mapsto\operatorname{coker}(\alpha_X)$.
--
--   **Formalization Note.** Parallel pairs are functors from `WalkingParallelPair`; the colimit functor is Mathlib's `colim`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pointwise cokernel of a natural transformation preserves finite colimits -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  {F G : C ⥤ D} (α : F ⟶ G)

/-- The functor sending `X` to the parallel pair `(α.app X, 0)` from `F.obj X` to `G.obj X`. -/
def pointwiseCokernelDiagram : C ⥤ (WalkingParallelPair ⥤ D) where
  obj X := parallelPair (α.app X) 0
  map f := parallelPairHomMk (F.map f) (G.map f) (α.naturality f).symm (by simp)
  map_id X := by ext j; cases j <;> simp [parallelPairHomMk]
  map_comp f g := by ext j; cases j <;> simp [parallelPairHomMk]

variable [PreservesFiniteColimits F] [PreservesFiniteColimits G]

/-- If `F` and `G` preserve finite colimits, so does `pointwiseCokernelDiagram α`. Registered as an instance. -/
instance pointwiseCokernelDiagram_preservesFiniteColimits :
    PreservesFiniteColimits (pointwiseCokernelDiagram α) where
  preservesFiniteColimits J _ _ :=
    preservesColimitsOfShape_of_evaluation _ J fun j => by
      cases j with
      | zero => change PreservesColimitsOfShape J F; infer_instance
      | one => change PreservesColimitsOfShape J G; infer_instance

theorem pointwiseCokernel_preservesFiniteColimits :
    PreservesFiniteColimits (pointwiseCokernelDiagram α ⋙ colim) := by
  exact comp_preservesFiniteColimits _ _

end WeilConjectures.CurveTrace



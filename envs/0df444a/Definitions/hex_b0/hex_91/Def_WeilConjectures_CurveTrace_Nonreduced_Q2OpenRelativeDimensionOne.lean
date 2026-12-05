-- Prove2me | Definitions.hex_b0.hex_91.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenRelativeDimensionOne
-- name    : WeilConjectures_CurveTrace_Nonreduced_Q2OpenRelativeDimensionOne
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:35.633585+00:00
-- url     : https://prove2.me/theorems/b091f758-1239-5855-9291-18819baa946d
-- title:
--   The fibre of a scheme over a field is the scheme itself
-- statement:
--   For $f:X\to\operatorname{Spec}k$ and the point $s$ of $\operatorname{Spec}k$, `fibreHomeomorphOverField` is the homeomorphism between the fibre $X_s$ and $X$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fibre of a scheme over a field is the scheme itself -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The fibre of `f : X ⟶ Spec k` over the unique point is homeomorphic to `X`. -/
private def fibreHomeomorphOverField {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (s : Spec (.of k)) : f.fiber s ≃ₜ X := by
  have hbase : f ⁻¹' ({s} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  exact (f.fiberHomeo s).trans ((Homeomorph.setCongr hbase).trans (Homeomorph.Set.univ X))

end WeilConjectures.CurveTrace.Nonreduced



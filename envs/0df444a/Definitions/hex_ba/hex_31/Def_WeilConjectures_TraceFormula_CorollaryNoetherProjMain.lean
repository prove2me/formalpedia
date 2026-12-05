-- Prove2me | Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
-- name    : WeilConjectures_TraceFormula_CorollaryNoetherProjMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:52.631552+00:00
-- url     : https://prove2.me/theorems/ba31a091-fc49-5b6e-9c1f-3e651e603de9
-- title:
--   Dimension of a smooth scheme over a field
-- statement:
--   If $f:Y\to\operatorname{Spec}K$ is smooth of relative dimension $n$, then the topological Krull dimension of $Y$ is at most $n$ (`topologicalKrullDim_le_of_smooth`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Definitions.hex_65.hex_eb.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjPts
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dimension of a smooth scheme over a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem topologicalKrullDim_le_of_smooth {K : Type} [Field K] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of K)) (n : ℕ) [SmoothOfRelativeDimension n f] :
    topologicalKrullDim Y ≤ n := by
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    have hu : f.base ⁻¹' {f.base y₀} = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim (f.base y) (f.base y₀)
    have h := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f n (f.base y₀)
      ⟨y₀, rfl⟩
    rw [hu] at h
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph, h]
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds Y) :=
      ⟨fun T ↦ hY (T.isIrreducible'.nonempty.to_subtype.map Subtype.val)⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

end WeilConjectures.TraceFormula.NoetherProj



-- Prove2me | Definitions.hex_5b.hex_91.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryCard
-- name    : WeilConjectures_PoincareDuality_CurveDualityBoundaryCard
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:49.864849+00:00
-- url     : https://prove2.me/theorems/5b91fbcc-c5ce-5faa-a9cd-54508a061925
-- title:
--   Boundary points of a curve
-- statement:
--   `BoundaryPoints g`: the $K$-points of a finite $K$-scheme $Z$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Boundary points of a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)] [Nonempty Z]

/-- The `K`-points of `Z`. -/
abbrev BoundaryPoints {K : Type} [Field K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K)) :=
  FibPt g (𝟙 (Spec (.of K)))

end WeilConjectures.PoincareDuality



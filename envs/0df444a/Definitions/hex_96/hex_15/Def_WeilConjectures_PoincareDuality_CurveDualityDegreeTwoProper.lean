-- Prove2me | Definitions.hex_96.hex_15.Def_WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper
-- name    : WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:56.258198+00:00
-- url     : https://prove2.me/theorems/9615a847-436a-52f8-bbf4-518415c472b9
-- title:
--   Constant sheaves when the boundary is empty
-- statement:
--   `shriekConstIso`: if $j$ is an isomorphism, $A\cong j_!A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sheaves when the boundary is empty -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality
open ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIso (jCompl i)]

/-- When `j` is an isomorphism, the constant sheaf on `X` is `j_!` of the constant sheaf on `U`. -/
private def shriekConstIso (A : Ab.{1}) :
    const X A ≅ (shriek (jCompl i)).obj (const (openCompl i).toScheme A) :=
  (constIso (inv (jCompl i)) A).symm ≪≫
    ((TraceFormula.Additivity.shriekIsoOfIso (asIso (jCompl i))).app _).symm

variable {K : Type} [Field K] [IsAlgClosed K] [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0)

end WeilConjectures.PoincareDuality



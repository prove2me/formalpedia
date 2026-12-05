-- Prove2me | Definitions.hex_5a.hex_0b.Def_WeilConjectures_PoincareDuality_CurveDualityAuxHeavy
-- name    : WeilConjectures_PoincareDuality_CurveDualityAuxHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:18.764529+00:00
-- url     : https://prove2.me/theorems/5a0bbb5c-b0ab-5d7b-98ab-da962c0489dc
-- title:
--   Compactly supported cohomology in degree 2 when the boundary is empty
-- statement:
--   `eA A`: $H^2(X,j_!A)\cong H^2(X,A)$ for the constant sheaf $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_40.hex_2f.Def_WeilConjectures_CurveTrace_HcBasicHeavy3
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology in degree 2 when the boundary is empty -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

/-- `H²(X, j_! A) ≅ H²(X, A)` for a constant sheaf `A`. -/
def eA (A : Ab.{1}) :
    SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (const (openCompl i).toScheme A)) 2 ≃+
      SmallEtaleCohomology Cb (const Cb A) 2 :=
  (hIso (eUA i A) 2).trans (CurveTrace.HcEquivOfTwoLe i c (const Cb A) 0)

end WeilConjectures.PoincareDuality.CurveDu



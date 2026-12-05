-- Prove2me | Definitions.hex_24.hex_c0.Def_WeilConjectures_CurveTrace_LccCurveExtension
-- name    : WeilConjectures_CurveTrace_LccCurveExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:17.368359+00:00
-- url     : https://prove2.me/theorems/24c01bfe-6763-5361-99e2-342ca3c1c807
-- title:
--   Local rings of a smooth curve are valuation rings
-- statement:
--   For an integral scheme $X$ smooth of relative dimension $1$ over a field, every local ring is a valuation ring (`valuation_stalk`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local rings of a smooth curve are valuation rings -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [SmoothOfRelativeDimension 1 c]

include c in

theorem valuation_stalk (x : X) : ValuationRing (X.presheaf.stalk x) := by
  rcases isClosed_or_eq_genericPoint c x with hx | rfl
  · have := WeilConjectures.Curve.isDVR_stalk c x hx
    infer_instance
  · infer_instance

end WeilConjectures.CurveTrace.CurveExtension



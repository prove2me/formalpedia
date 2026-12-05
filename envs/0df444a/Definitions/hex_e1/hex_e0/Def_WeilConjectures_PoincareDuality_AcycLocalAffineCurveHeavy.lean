-- Prove2me | Definitions.hex_e1.hex_e0.Def_WeilConjectures_PoincareDuality_AcycLocalAffineCurveHeavy
-- name    : WeilConjectures_PoincareDuality_AcycLocalAffineCurveHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:25:00.761469+00:00
-- url     : https://prove2.me/theorems/e1e016e2-f398-5a36-9c92-f16dbc5bd129
-- title:
--   Picard group of the function field and line bundles on an affine curve
-- statement:
--   `picRes`: the map from divisor classes of the function field to $H^1(U,\mathbb G_m)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c6.hex_41.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy
import Definitions.hex_b4.hex_85.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1
import Definitions.hex_53.hex_e2.Def_WeilConjectures_PoincareDuality_AcycLocalAffineCurve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Picard group of the function field and line bundles on an affine curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.OpenDivisors

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]

section Pic

variable [Algebra (RatFunc k) U.functionField] [FiniteDimensional (RatFunc k) U.functionField]

/-- The map from divisor classes of the function field to `H¹(U, 𝔾_m)`. -/
def picRes : letI := ffAlg d; Pic k U.functionField →+ (Gm U).H 1 := by
  letI := ffAlg d
  refine QuotientAddGroup.lift _ ((openClass d).comp (res d)) ?_
  rintro D ⟨f, hf, hD⟩
  have he : res d D = unitDiv d (Units.mk0 f hf) := by
    ext x
    rw [res_apply, hD, unitDiv_apply]
    rfl
  change openClass d (res d D) = 0
  rw [he, openClass_unitDiv]

end Pic

end WeilConjectures.PoincareDuality.AffineCurve



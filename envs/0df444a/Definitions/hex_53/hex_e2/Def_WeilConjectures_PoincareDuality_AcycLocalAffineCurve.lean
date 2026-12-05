-- Prove2me | Definitions.hex_53.hex_e2.Def_WeilConjectures_PoincareDuality_AcycLocalAffineCurve
-- name    : WeilConjectures_PoincareDuality_AcycLocalAffineCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:38.074662+00:00
-- url     : https://prove2.me/theorems/53e2fd79-dcac-550f-b65e-70edd49c3d09
-- title:
--   Divisors on an affine curve
-- statement:
--   For a dense open $d:U\to C$ of a curve, $U$ is separated, distinct points give distinct places, and `res` restricts divisors of the function field to $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Divisors on an affine curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.OpenDivisors

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]

omit [IsAffine U] in

lemma placeOf_injective_of_separated [IsSeparated d] : Function.Injective (placeOf d) := by
  intro x y h
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have hxy : x.1 (default : Spec (CommRingCat.of k)) = y.1 (default : Spec (CommRingCat.of k)) :=
    AlgebraicCurve.eq_of_range_stalk_eq d _ _ (by rw [placeOf_spec, placeOf_spec, h])
  have : toSection d x = toSection d y := (pointEquivClosedPoint d).injective
    (Subtype.ext (by rw [pointEquiv_toSection, pointEquiv_toSection, hxy]))
  exact Subtype.ext (congrArg Subtype.val this)

/-- The open immersion `d` is separated. Registered as an instance. -/
instance instIsSeparated : IsSeparated d := inferInstance

lemma placeOf_injective' : Function.Injective (placeOf d) := placeOf_injective_of_separated d

/-- Restriction of divisors of the function field to the points of `U`. -/
def res : letI := ffAlg d; Divisor k U.functionField →+ (Points d →₀ ℤ) :=
  letI := ffAlg d
  Finsupp.comapDomain.addMonoidHom (placeOf_injective' d)

lemma res_apply (D : letI := ffAlg d; Divisor k U.functionField) (x : Points d) :
    res d D x = D (placeOf d x) := rfl

end WeilConjectures.PoincareDuality.AffineCurve



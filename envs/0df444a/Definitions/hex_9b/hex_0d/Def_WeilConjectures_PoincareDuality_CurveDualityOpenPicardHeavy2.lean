-- Prove2me | Definitions.hex_9b.hex_0d.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy2
-- name    : WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:25:02.428555+00:00
-- url     : https://prove2.me/theorems/9b0d03ea-9761-564b-bab0-78d5c230f61f
-- title:
--   Picard group of the function field and the open curve
-- statement:
--   `picOpen`: the map from divisor classes of the function field to $H^1(U,\mathbb G_m)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c6.hex_41.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy
import Definitions.hex_b4.hex_85.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Picard group of the function field and the open curve -/

open private WeilConjectures.PoincareDuality.OpenDivisors.divisorOpen from Definitions.hex_b4.hex_85.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors
open private divisorOpen from Definitions.hex_b4.hex_85.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

/-- The map from divisor classes of the function field to `H¹(U, 𝔾_m)`. -/
def picOpen [SmoothOfRelativeDimension 1 (j ≫ c)] :
    letI := ffAlg c
    Pic K X.functionField →+ (Gm U).H 1 := by
  letI := ffAlg c
  refine QuotientAddGroup.lift _ (divisorOpen c j) ?_
  rintro D ⟨f, hf, hD⟩
  let u := Units.mk0 f hf
  have he : (Finsupp.domCongr (placeEquiv c).symm) D = unitDiv c u := by
    ext x
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm, hD, unitDiv_apply]
    rfl
  change openClass (j ≫ c) (restrict c j ((Finsupp.domCongr (placeEquiv c).symm) D)) = 0
  rw [he, restrict_unitDiv, openClass_unitDiv]

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors



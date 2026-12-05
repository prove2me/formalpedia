-- Prove2me | Definitions.hex_b4.hex_85.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1
-- name    : WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:33.882767+00:00
-- url     : https://prove2.me/theorems/b485ae97-736d-5b67-85c5-3c25f020b588
-- title:
--   Line bundles of divisors on an open curve
-- statement:
--   `openClass`: the class in $H^1(U,\mathbb G_m)$ of a divisor on $U$; divisors of functions have zero class.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors
import Definitions.hex_14.hex_fd.Def_WeilConjectures_Etale_CurveGmHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Line bundles of divisors on an open curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

/-- The class in `H¹(U, 𝔾_m)` of a divisor on `U`. -/
def openClass : (Points d →₀ ℤ) →+ (Gm U).H 1 :=
  (H1Gm_equiv d).toAddMonoidHom.comp
    ((QuotientAddGroup.mk' _).comp (globalDivEquiv d).symm.toAddMonoidHom)

theorem openClass_unitDiv (f : U.functionFieldˣ) : openClass d (unitDiv d f) = 0 := by
  simp only [openClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, unitDiv,
    AddEquiv.symm_apply_apply]
  let g := ((divMap d).hom.app (op (termObj U))).hom
  change H1Gm_equiv d (QuotientAddGroup.mk' g.range (g (globalUnit U f))) = 0
  rw [show QuotientAddGroup.mk' g.range (g (globalUnit U f)) = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨globalUnit U f, rfl⟩, map_zero]

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

/-- Divisors of the function field, restricted to `U` and sent to `H¹(U, 𝔾_m)`. -/
private def divisorOpen [SmoothOfRelativeDimension 1 (j ≫ c)] :
    letI := ffAlg c
    Divisor K X.functionField →+ (Gm U).H 1 :=
  letI := ffAlg c
  (openClass (j ≫ c)).comp ((restrict c j).comp (Finsupp.domCongr (placeEquiv c).symm).toAddMonoidHom)

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors



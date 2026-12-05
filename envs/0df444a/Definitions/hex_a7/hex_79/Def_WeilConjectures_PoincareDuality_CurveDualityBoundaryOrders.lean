-- Prove2me | Definitions.hex_a7.hex_79.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders
-- name    : WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:54:35.077074+00:00
-- url     : https://prove2.me/theorems/a779a6b2-f20d-5903-9889-4c6e977fc9f7
-- title:
--   Splitting points of a curve into open and boundary points
-- statement:
--   Points of $X$ are the disjoint union of points of $U$ and boundary points, so divisors split accordingly; units of the function fields of $X$ and $U$ agree.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_51.Def_WeilConjectures_CurveTrace_PerfectPointOpenClosedPartition
import Definitions.hex_5b.hex_91.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryCard
import Definitions.hex_ab.hex_43.Def_WeilConjectures_PoincareDuality_CurveDualityDivisorMod

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Splitting points of a curve into open and boundary points -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace
open WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  [Nonempty (openCompl i).toScheme] [Nonempty Z]

local notation "B" => BoundaryPoints (i ≫ c)

/-- Points of `X` are points of `U` or boundary points. -/
private def pointSplit : Points ((jCompl i) ≫ c) ⊕ B ≃ Points c :=
  ((Equiv.sumCongr (WeilConjectures.CurveTrace.Twist.curvePointFibEquiv ((jCompl i) ≫ c)) (Equiv.refl B)).trans
    (openClosedFibPointEquiv c i)).trans (WeilConjectures.CurveTrace.Twist.curvePointFibEquiv c).symm

/-- Divisors on `X` split into divisors on `U` and on the boundary. -/
private def splitDiv (A : Type*) [AddCommMonoid A] :
    (Points c →₀ A) ≃+ (Points ((jCompl i) ≫ c) →₀ A) × (B →₀ A) :=
  (Finsupp.domCongr (pointSplit c i).symm).trans Finsupp.sumFinsuppAddEquivProdFinsupp

variable [CompactSpace X] [IsIntegral (openCompl i).toScheme] [CompactSpace (openCompl i).toScheme]
  [SmoothOfRelativeDimension 1 ((jCompl i) ≫ c)]

/-- Units of the function field of `X` are units of that of `U`. -/
private def fieldUnits : Additive X.functionFieldˣ ≃+ Additive (openCompl i).toScheme.functionFieldˣ :=
  (Units.mapEquiv (fieldIso (jCompl i)).toMulEquiv).toAdditive

/-- The same identification modulo `n`-th powers. -/
private def fieldUnitsMod (n : ℕ) :
    Mod (Additive X.functionFieldˣ) n ≃+ Mod (Additive (openCompl i).toScheme.functionFieldˣ) n :=
  modEquiv n (fieldUnits i)

end WeilConjectures.PoincareDuality.OpenDivisors



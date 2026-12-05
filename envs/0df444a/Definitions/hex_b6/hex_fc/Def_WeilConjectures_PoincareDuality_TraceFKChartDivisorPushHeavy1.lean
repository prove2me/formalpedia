-- Prove2me | Definitions.hex_b6.hex_fc.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy1
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:58.189703+00:00
-- url     : https://prove2.me/theorems/b6fc1194-c00b-5c11-a88c-cc91bf3002e9
-- title:
--   Summing over the fibre
-- statement:
--   `chartDivisorSum V φ y`: the sum of $\varphi$ over the rational points above $y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_23.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibreEquiv
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Summing over the fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in
/-- The sum of `φ` over the rational points above `y`. -/
private def chartDivisorSum (V : Y.Etale)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj V) : ℤ := by
  let : Finite (FibPt f (y.1 ≫ V.hom)) := fibPt_finite
  exact ∑ᶠ t : FibPt f (y.1 ≫ V.hom), φ (chartDivisorPointLift f cX cY hf V y t)

variable [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

end WeilConjectures.PoincareDuality.TraceFK



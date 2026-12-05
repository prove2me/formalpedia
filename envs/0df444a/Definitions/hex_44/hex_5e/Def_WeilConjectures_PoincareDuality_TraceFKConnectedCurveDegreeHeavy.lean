-- Prove2me | Definitions.hex_44.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegreeHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegreeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:38:31.927586+00:00
-- url     : https://prove2.me/theorems/445e91a3-1e7f-42a2-9429-7ce44814d4f4
-- title:
--   The degree on compactly supported H² of an open curve
-- statement:
--   `connectedCurve_degree`: $H^2(P,j_!\mathbb Z/n)\cong\mathbb Z/n$ for an open of a connected smooth proper curve.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, construction of the trace for curves, pp. 136–137 (PDF pp. 152–153): H²(X, μ_n) ≅ ℤ/n through the Kummer sequence, and for a non-complete curve through its smooth compactification. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_40.hex_2f.Def_WeilConjectures_CurveTrace_HcBasicHeavy3
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_8c.hex_40.Def_WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegree

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree on compactly supported H² of an open curve -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K : Type} [Field K] [IsAlgClosed K]
  {P Z : Scheme.{0}} [IsIntegral P]
  (cP : P ⟶ Spec (.of K)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
  (i : Z ⟶ P) [IsClosedImmersion i] [IsFinite (i ≫ cP)]
  (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- `H²(P, j_! ℤ/n) ≅ ℤ/n` for an open of a connected smooth proper curve. -/
def connectedCurve_degree :
    ((shriek (jCompl i)).obj (constZN (openCompl i).toScheme n)).H 2 ≃+ ZMod n :=
  (hIso ((shriek (jCompl i)).mapIso (connectedCurve_coefficientIso i n)) 2).trans
    ((CurveTrace.HcEquivOfTwoLe i cP (constZN P n) 0).trans
      ((hIso (constIsoMu cP n hζ) 2).trans (HigherDirectImage.Curve.H2muEquivZMod cP n hn)))

end WeilConjectures.PoincareDuality.TraceFK



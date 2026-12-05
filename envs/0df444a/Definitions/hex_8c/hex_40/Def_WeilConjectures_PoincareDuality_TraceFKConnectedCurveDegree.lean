-- Prove2me | Definitions.hex_8c.hex_40.Def_WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegree
-- name    : WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegree
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:07.709042+00:00
-- url     : https://prove2.me/theorems/8c405fce-b8be-5846-84bd-a06a5e7824ab
-- title:
--   Constant coefficients on the complement of a closed subscheme
-- statement:
--   `connectedCurve_coefficientIso`: $\mathbb Z/n$ on $U$ is the restriction of $\mathbb Z/n$ on $P$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Definitions.hex_9f.hex_70.Def_WeilConjectures_Etale_TraceFlatSupportTrace
import Definitions.hex_f7.hex_3d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericCover
import Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
import Definitions.hex_41.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericIncl
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant coefficients on the complement of a closed subscheme -/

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

/-- The constant sheaf `ℤ/n` on `U` as the restriction of that on `P`. -/
def connectedCurve_coefficientIso :
    constZN (openCompl i).toScheme n ≅ (restr (jCompl i)).obj (constZN P n) :=
  (constIso (jCompl i) (ZN n)).symm ≪≫
    (restrIsoPullback (jCompl i)).symm.app (constZN P n)

end WeilConjectures.PoincareDuality.TraceFK



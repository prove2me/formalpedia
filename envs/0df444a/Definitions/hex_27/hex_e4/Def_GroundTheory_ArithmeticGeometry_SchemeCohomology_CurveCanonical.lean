-- Prove2me | Definitions.hex_27.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:17.897668+00:00
-- url     : https://prove2.me/theorems/27e4505b-a2de-5847-b46c-2fa1acb30418
-- title:
--   Curve Canonical
-- statement:
--   Definitions and structural lemmas for Curve Canonical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCanonical.lean

import Mathlib
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Theorems.hex_df.hex_e5.Thm_GroundTheory_FunctionField_WeilDifferential_exists_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology Module MonoidalCategory
universe u
namespace GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField]
omit [IsProper (X ↘ Spec (.of k))] [IsFunctionField k X.functionField] in

noncomputable def invertibleDegree {L : X.Modules} (hL : IsInvertibleSheaf L) : ℤ :=
  WeilDivisor.degree (k := k) (divisorOfInvertible hL)
variable (hX : topologicalKrullDim X ≤ 1)
noncomputable def canonicalDifferential : WeilDifferential k X.functionField :=
  (WeilDifferential.exists_ne_zero (k := k) (K := X.functionField)).choose
noncomputable def canonicalDivisor : WeilDivisor X :=
  (divisorEquiv (k := k) hX).symm (canonicalDifferential (k := k) (X := X)).divisor
noncomputable def canonicalSheaf : X.Modules :=
  divisorSheaf (canonicalDivisor (k := k) hX)
end GroundTheory.Arith.SchemeCoh



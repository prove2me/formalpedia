-- Prove2me | Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:12.200444+00:00
-- url     : https://prove2.me/theorems/e49d27da-804d-47ba-9a94-9b01e200a5f7
-- title:
--   Curve Function Field
-- statement:
--   Definitions and structural lemmas for Curve Function Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
namespace GroundTheory.Arith.SchemeCoh
section Algebra
variable (k R K : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
  [IsScalarTower k R K]
end Algebra
section Scheme
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
end Scheme
end GroundTheory.Arith.SchemeCoh



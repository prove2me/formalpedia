-- Prove2me | Definitions.hex_6a.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RealLieGroupChartsSmooth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RealLieGroupChartsSmooth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:21:45.867807+00:00
-- url     : https://prove2.me/theorems/6aef9f25-79a3-5858-a47e-462ad35514ec
-- title:
--   Real Lie Group Charts Smooth
-- statement:
--   Definitions and structural lemmas for Real Lie Group Charts Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/RealLieGroupChartsSmooth.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_f8.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianChartScalarInvariance
import Definitions.hex_ce.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceGeometricEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep
open scoped ContDiff
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end



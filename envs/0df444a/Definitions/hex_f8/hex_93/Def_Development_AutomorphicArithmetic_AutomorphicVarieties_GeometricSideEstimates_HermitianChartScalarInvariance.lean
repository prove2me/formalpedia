-- Prove2me | Definitions.hex_f8.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianChartScalarInvariance
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianChartScalarInvariance
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:17:14.727377+00:00
-- url     : https://prove2.me/theorems/f8934e5d-820c-52fc-a5e4-f07487c7d628
-- title:
--   Hermitian Chart Scalar Invariance
-- statement:
--   Definitions and structural lemmas for Hermitian Chart Scalar Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HermitianChartScalarInvariance.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
import Definitions.hex_2f.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SmoothSumLeftRightMulOrder
import Definitions.hex_d2.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SumDer
import Definitions.hex_0e.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_QuadraticFormGradientFormula
import Definitions.hex_e2.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_DerivSimilitudeCharAtOneEqTrace
import Definitions.hex_8b.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometryOfNumbersLatticeEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Lit.Bor
open scoped ContDiff



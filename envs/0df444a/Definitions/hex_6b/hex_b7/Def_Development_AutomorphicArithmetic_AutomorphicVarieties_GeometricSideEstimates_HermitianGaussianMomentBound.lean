-- Prove2me | Definitions.hex_6b.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianGaussianMomentBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianGaussianMomentBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:15:24.122374+00:00
-- url     : https://prove2.me/theorems/6bb7648f-c525-5a6d-8cfa-7e1e889f2965
-- title:
--   Hermitian Gaussian Moment Bound
-- statement:
--   Definitions and structural lemmas for Hermitian Gaussian Moment Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HermitianGaussianMomentBound.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
import Definitions.hex_b8.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_LatticePointCountBound
import Definitions.hex_ce.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceGeometricEstimate
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Definitions.hex_e2.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_DerivSimilitudeCharAtOneEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor



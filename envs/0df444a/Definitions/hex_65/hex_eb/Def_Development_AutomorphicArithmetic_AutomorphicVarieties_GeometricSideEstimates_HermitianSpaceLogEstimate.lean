-- Prove2me | Definitions.hex_65.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceLogEstimate
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceLogEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:15:05.326754+00:00
-- url     : https://prove2.me/theorems/65eba64d-d0d2-58dd-bc59-e365595c3893
-- title:
--   Hermitian Space Log Estimate
-- statement:
--   Definitions and structural lemmas for Hermitian Space Log Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HermitianSpaceLogEstimate.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideUpperBound
import Definitions.hex_2e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GlobalGeometricEstimateOfLocal
import Definitions.hex_8b.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometryOfNumbersLatticeEstimate
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
import Definitions.hex_ce.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceGeometricEstimate
import Definitions.hex_43.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_QhtFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Automorphic



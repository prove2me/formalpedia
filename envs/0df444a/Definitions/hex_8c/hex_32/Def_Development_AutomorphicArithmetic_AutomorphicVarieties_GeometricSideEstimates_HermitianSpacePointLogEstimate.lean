-- Prove2me | Definitions.hex_8c.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpacePointLogEstimate
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpacePointLogEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:16:23.323216+00:00
-- url     : https://prove2.me/theorems/8c3280d0-4709-5347-95c8-9c09a1ef0ac0
-- title:
--   Hermitian Space Point Log Estimate
-- statement:
--   Definitions and structural lemmas for Hermitian Space Point Log Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HermitianSpacePointLogEstimate.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_8e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideLowerBound
import Definitions.hex_5e.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_NsmulOrbitBoundedOfCompact
import Definitions.hex_8b.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometryOfNumbersLatticeEstimate
import Definitions.hex_2e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GlobalGeometricEstimateOfLocal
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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor



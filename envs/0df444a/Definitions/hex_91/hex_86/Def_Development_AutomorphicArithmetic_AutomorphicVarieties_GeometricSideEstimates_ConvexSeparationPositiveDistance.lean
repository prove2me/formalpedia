-- Prove2me | Definitions.hex_91.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_ConvexSeparationPositiveDistance
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_ConvexSeparationPositiveDistance
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:03:42.340502+00:00
-- url     : https://prove2.me/theorems/9186c3ca-68a9-5158-b178-5eafe49f38d2
-- title:
--   Convex Separation Positive Distance
-- statement:
--   Definitions and structural lemmas for Convex Separation Positive Distance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/ConvexSeparationPositiveDistance.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_00.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PositivityAtAllPlaces
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_80.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_FinField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.V.Lit.Geo



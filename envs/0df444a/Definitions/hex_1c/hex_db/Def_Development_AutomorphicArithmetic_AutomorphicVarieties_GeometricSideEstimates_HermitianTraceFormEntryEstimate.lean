-- Prove2me | Definitions.hex_1c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianTraceFormEntryEstimate
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianTraceFormEntryEstimate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:24:20.571156+00:00
-- url     : https://prove2.me/theorems/1cdbb348-df8a-5102-ae6e-051a83a8f050
-- title:
--   Hermitian Trace Form Entry Estimate
-- statement:
--   Definitions and structural lemmas for Hermitian Trace Form Entry Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HermitianTraceFormEntryEstimate.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_6c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_TwoSidedBoundOfPointwiseBounds
import Definitions.hex_8b.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometryOfNumbersLatticeEstimate
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
import Definitions.hex_e2.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_DerivSimilitudeCharAtOneEqTrace
import Definitions.hex_2e.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SecondOrderTaylorRemainderBound
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Definitions.hex_9b.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceMomentIdentity
import Definitions.hex_1b.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianTraceFormEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
end



-- Prove2me | Definitions.hex_e5.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_InfinitePlaceNormContinuity
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_InfinitePlaceNormContinuity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:00:41.353825+00:00
-- url     : https://prove2.me/theorems/e553bf7f-1103-51c3-b402-69efbbe1fe91
-- title:
--   Infinite Place Norm Continuity
-- statement:
--   Definitions and structural lemmas for Infinite Place Norm Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/InfinitePlaceNormContinuity.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_29.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HeightBoundOfQuasiHeightLe
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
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
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
end



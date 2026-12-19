-- Prove2me | Definitions.hex_00.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PositivityAtAllPlaces
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PositivityAtAllPlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:59:50.388264+00:00
-- url     : https://prove2.me/theorems/00501568-8d49-5d9b-9772-b86789a84df1
-- title:
--   Positivity At All Places
-- statement:
--   Definitions and structural lemmas for Positivity At All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/PositivityAtAllPlaces.lean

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
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.Reduction



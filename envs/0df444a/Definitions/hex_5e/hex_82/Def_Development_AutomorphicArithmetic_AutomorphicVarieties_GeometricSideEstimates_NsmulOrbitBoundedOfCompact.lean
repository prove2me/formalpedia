-- Prove2me | Definitions.hex_5e.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_NsmulOrbitBoundedOfCompact
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_NsmulOrbitBoundedOfCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:06:19.717538+00:00
-- url     : https://prove2.me/theorems/5e82c6d9-b10f-5bbb-8ad1-9ccc41cbb4bf
-- title:
--   Nsmul Orbit Bounded Of Compact
-- statement:
--   Definitions and structural lemmas for Nsmul Orbit Bounded Of Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/NsmulOrbitBoundedOfCompact.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_e5.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_InfinitePlaceNormContinuity
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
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
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum Filter Topology



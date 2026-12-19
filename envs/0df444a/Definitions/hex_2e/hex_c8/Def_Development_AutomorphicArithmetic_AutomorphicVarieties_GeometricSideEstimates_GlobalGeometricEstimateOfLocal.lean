-- Prove2me | Definitions.hex_2e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GlobalGeometricEstimateOfLocal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GlobalGeometricEstimateOfLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:58:51.066277+00:00
-- url     : https://prove2.me/theorems/2ec8a2fb-74a2-54b5-813c-1819b3349144
-- title:
--   Global Geometric Estimate Of Local
-- statement:
--   Definitions and structural lemmas for Global Geometric Estimate Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/GlobalGeometricEstimateOfLocal.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm



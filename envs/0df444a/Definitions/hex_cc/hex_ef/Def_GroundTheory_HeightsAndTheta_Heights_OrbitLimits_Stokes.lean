-- Prove2me | Definitions.hex_cc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Stokes
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Stokes
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:38:45.05261+00:00
-- url     : https://prove2.me/theorems/ccef0733-1768-4f07-949c-fc8d84d08452
-- title:
--   Stokes
-- statement:
--   Definitions and structural lemmas for Stokes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Stokes.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_19.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsBilinear
import Definitions.hex_74.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegrePartition
import Definitions.hex_9c.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar ptsIntegral pot segre)
end GroundTheory.Heights₂.Heights



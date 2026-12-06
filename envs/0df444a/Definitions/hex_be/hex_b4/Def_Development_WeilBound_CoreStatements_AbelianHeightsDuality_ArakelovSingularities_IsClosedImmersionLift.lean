-- Prove2me | Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:51:47.117391+00:00
-- url     : https://prove2.me/theorems/beb4aca7-49c1-5025-ba52-19d30ff6fa8b
-- title:
--   Is Closed Immersion Lift
-- statement:
--   Definitions and structural lemmas for Is Closed Immersion Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/IsClosedImmersionLift.lean

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
namespace GlobalTheory.Amb
variable (k : Type) [CommRing k]
end GlobalTheory.Amb



-- Prove2me | Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:06:07.456273+00:00
-- url     : https://prove2.me/theorems/177dbc18-de1a-57a2-8ee7-5698f40bbc0b
-- title:
--   PAPrime Chart Levi
-- statement:
--   Definitions and structural lemmas for PAPrime Chart Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartLevi.lean

import Mathlib
import Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
open scoped ContDiff
end GroundTheory.Heights₂.Heights.LowerBoundFree



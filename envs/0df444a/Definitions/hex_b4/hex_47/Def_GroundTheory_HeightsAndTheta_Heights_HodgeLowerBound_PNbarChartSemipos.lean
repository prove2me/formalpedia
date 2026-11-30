-- Prove2me | Definitions.hex_b4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarChartSemipos
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarChartSemipos
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:17.264111+00:00
-- url     : https://prove2.me/theorems/b4473cfd-4e99-59d9-b8ec-ed063320be87
-- title:
--   PNbar Chart Semipos
-- statement:
--   Definitions and structural lemmas for PNbar Chart Semipos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarChartSemipos.lean

import Mathlib
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Definitions.hex_5d.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartMargin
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
end GroundTheory.Heights₂.Heights.LowerBoundFree



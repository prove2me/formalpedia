-- Prove2me | Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:53.952178+00:00
-- url     : https://prove2.me/theorems/99b5c1a1-26bf-57e1-9320-44027b00e85e
-- title:
--   PMu Measure Limit
-- statement:
--   Definitions and structural lemmas for PMu Measure Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuMeasureLimit.lean

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_06.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
import Definitions.hex_8b.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTruncLimit
import Definitions.hex_6c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
import Definitions.hex_07.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
import Definitions.hex_fd.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomMeanMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
end GroundTheory.Heights₂.Heights.LowerBoundFree



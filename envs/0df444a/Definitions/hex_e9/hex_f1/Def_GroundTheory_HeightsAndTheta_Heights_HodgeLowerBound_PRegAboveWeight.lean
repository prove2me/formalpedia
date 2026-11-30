-- Prove2me | Definitions.hex_e9.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRegAboveWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRegAboveWeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:29:58.606601+00:00
-- url     : https://prove2.me/theorems/e9f11e3b-44a8-5614-8c8a-e13dcf9a1e2e
-- title:
--   PReg Above Weight
-- statement:
--   Definitions and structural lemmas for PReg Above Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRegAboveWeight.lean

import Mathlib
import Definitions.hex_fc.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRegAboveWeight
import Definitions.hex_25.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBdPtsNull
import Definitions.hex_73.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDivisorPreimageNull
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_ec.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartMollifiedBounds
import Definitions.hex_e0.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ChartFun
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
end GroundTheory.Heights₂.Heights.LowerBoundFree



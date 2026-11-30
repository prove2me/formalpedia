-- Prove2me | Definitions.hex_96.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagRatioFieldEq
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagRatioFieldEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:14.956797+00:00
-- url     : https://prove2.me/theorems/96d40505-eecf-5855-9cde-d9b11f8c61d3
-- title:
--   PHodge Flag Ratio Field Eq
-- statement:
--   Definitions and structural lemmas for PHodge Flag Ratio Field Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagRatioFieldEq.lean

import Mathlib
import Definitions.hex_d5.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagRatioFieldEq
import Definitions.hex_2b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRatioFieldSpan
import Definitions.hex_41.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagSpan
import Definitions.hex_26.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPivotMinorFlag
import Definitions.hex_b0.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
import Definitions.hex_c3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRatioFieldSpan
import Definitions.hex_7b.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagSpan
import Definitions.hex_8d.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPivotMinorFlag
import Definitions.hex_f4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenMat0FrEqMap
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
end GroundTheory.Heights₂.Heights.LowerBoundFree



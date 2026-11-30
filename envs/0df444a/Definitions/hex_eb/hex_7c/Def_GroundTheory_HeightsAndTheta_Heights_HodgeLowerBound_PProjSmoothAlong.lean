-- Prove2me | Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:04.339923+00:00
-- url     : https://prove2.me/theorems/eb7c14c7-f096-57bf-87d3-7934c793d9b1
-- title:
--   PProj Smooth Along
-- statement:
--   Definitions and structural lemmas for PProj Smooth Along, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PProjSmoothAlong.lean

import Mathlib
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_d3.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHoloInjDerivInj
import Definitions.hex_81.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLocalOrbitChart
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
open scoped ContDiff
end GroundTheory.Heights₂.Heights.LowerBoundFree



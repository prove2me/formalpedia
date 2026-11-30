-- Prove2me | Definitions.hex_0a.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVerticalTwistGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVerticalTwistGenDeg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:48:01.071735+00:00
-- url     : https://prove2.me/theorems/0a9369aa-9df2-559d-a425-2d85f27b66dc
-- title:
--   PVertical Twist Gen Deg
-- statement:
--   Definitions and structural lemmas for PVertical Twist Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVerticalTwistGenDeg.lean

import Mathlib
import Definitions.hex_50.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVerticalTwistGenDeg
import Definitions.hex_33.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PVerticalGenericDeg
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.HilbertSamuel
namespace VerticalTwistGenDeg
attribute [local instance] MvPolynomial.algebraMvPolynomial
end VerticalTwistGenDeg
end GroundTheory.Heights₂.Heights.LowerBoundFree



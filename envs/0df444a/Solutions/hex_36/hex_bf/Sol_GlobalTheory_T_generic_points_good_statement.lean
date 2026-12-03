-- Prove2me | solution 1 for GlobalTheory.T.generic_points_good_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:18:37.204155+00:00
-- url     : https://prove2.me/submissions/f61b3efc-d01d-47cd-8742-c4a2abe8a315

import Mathlib
import Definitions.hex_44.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatement
import Mathlib
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_d1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatementStatement
import Theorems.hex_58.hex_4f.Thm_GlobalTheory_CompanionTheory_Ggeo_blockProjection_genericPoints_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.GenericPointsAvoidBadLocus.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.blockProjection_genericPoints_good | exact GlobalTheory.CompanionTheory.Ggeo.blockProjection_genericPoints_good | (intros; apply GlobalTheory.CompanionTheory.Ggeo.blockProjection_genericPoints_good <;> assumption)
end _root_.GlobalTheory.T

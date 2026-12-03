-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurveSmallCountLower_statement_iff_92bd88a59254
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:00.768468+00:00
-- url     : https://prove2.me/submissions/893d5647-91f9-4e40-aef3-e265e2b76e2a

import Mathlib
import Definitions.hex_09.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurveSmallCountLower
import Definitions.hex_8e.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveCountLower
import Definitions.hex_eb.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurveSmallCountLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel.CurveSmallCountLower
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CurveSmallCountLower
theorem _root_.solution : CurveSmallCountLower.Statement ↔ Targets.CurveCountLower.Statement :=
  Iff.rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.CurveSmallCountLower

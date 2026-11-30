-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ChartCont_proof_6c6a36e601a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:53:06.005243+00:00
-- url     : https://prove2.me/submissions/38ef0cd1-6a52-497b-bbc2-99a2ea10e215

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_49.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PChartCont
import Theorems.hex_e4.hex_78.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_chart_continuousOn_16fccfee7df0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ChartCont
theorem _root_.solution : ChartCont.Statement := by
  intro X _ D A U hU
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · exact continuousOn_of_chart_continuousOn A hU f fun j => (hf j).continuousOn
  · exact continuousOn_of_chart_continuousOn A hU g fun j => (hg j).continuousOn
end ChartCont
end GroundTheory.Heights₂.Heights.AnalyticLimit

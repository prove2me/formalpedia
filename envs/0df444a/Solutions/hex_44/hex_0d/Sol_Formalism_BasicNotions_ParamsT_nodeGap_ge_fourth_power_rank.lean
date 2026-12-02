-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.nodeGap_ge_fourth_power_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:30.630061+00:00
-- url     : https://prove2.me/submissions/45c52f8b-395c-4849-82dd-9e011aec23f1

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_bc.hex_2c.Thm_P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_heightBound_929d4c0d9ac9
import Theorems.hex_38.hex_d5.Thm_Formalism_BasicNotions_ParamsT_heightBound_ge_fourth_power_rank
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    D.NodeGap (256 * (D.R.r : ℝ) ^ 4) :=
  P.nodeGap_ge_heightBound.mono T.heightBound_ge_fourth_power_rank
end ParamsT
end Formalism.BasicNotions

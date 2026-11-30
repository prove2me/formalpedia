-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:43.516224+00:00
-- url     : https://prove2.me/submissions/95a22878-efe9-4444-a918-2e5150fe72ae

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Theorems.hex_c3.hex_c5.Thm_Formalism_BasicNotions_ParamsT_four_dvd_nP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : Even T.nP :=
  even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) T.four_dvd_nP)
end ParamsT
end Formalism.BasicNotions

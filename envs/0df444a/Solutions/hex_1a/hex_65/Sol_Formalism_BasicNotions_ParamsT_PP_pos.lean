-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.PP_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:23:25.456402+00:00
-- url     : https://prove2.me/submissions/96aeff16-6ba8-4087-99ed-f7cbe2aadf0b

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P)
    (hZ : 0 < zBase L) : 0 < T.PP := by
  rw [T.PP_eq]; have := T.one_le_CP; positivity
end ParamsT
end Formalism.BasicNotions

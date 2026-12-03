-- Prove2me | solution 1 for Formalism.MainNotions.J.lenAtT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:48.642039+00:00
-- url     : https://prove2.me/submissions/e20e3df2-b41b-4ce9-bee9-02ca2572acdb

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Definitions.hex_2e.hex_42.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_LenAtT
import Theorems.hex_72.hex_d1.Thm_Formalism_BasicNotions_D7_lenLoc_atT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hAtT : NuAtTDef D L) : LenAtT D L :=
  fun u w hw => D.lenLoc_atT hAtT u w hw
end Formalism.MainNotions.J

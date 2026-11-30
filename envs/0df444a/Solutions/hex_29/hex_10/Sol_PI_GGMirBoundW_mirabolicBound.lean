-- Prove2me | solution 1 for PI.GGMirBoundW.mirabolicBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:12:18.552827+00:00
-- url     : https://prove2.me/submissions/4500ac34-007f-4c9f-a504-204ecb45f8e8

import Mathlib
import Definitions.hex_7e.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_Development
import Definitions.hex_15.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_LastRowMul
import Definitions.hex_38.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_RowExists
import Definitions.hex_12.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_CharSumOne
import Definitions.hex_05.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_CardNonzero
import Definitions.hex_03.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_MirabolicBound
import Theorems.hex_28.hex_ad.Thm_PI_GGMirBoundW_baseProp
import Theorems.hex_6b.hex_77.Thm_PI_GGMirBoundW_blkFacts
import Theorems.hex_26.hex_dd.Thm_PI_GGMirBoundW_charOrth
import Theorems.hex_5f.hex_17.Thm_PI_GGMirBoundW_colFacts
import Theorems.hex_47.hex_3f.Thm_PI_GGMirBoundW_conjCol
import Theorems.hex_1a.hex_9a.Thm_PI_GGMirBoundW_mirabolicBound_of_steps
import Theorems.hex_cb.hex_41.Thm_PI_GGMirBoundW_rowExists
import Theorems.hex_70.hex_9d.Thm_PI_GGMirBoundW_sepLemma
import Theorems.hex_2d.hex_e5.Thm_PI_GGMirBoundW_stepOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.GGMirBoundW
namespace PI.GGMirBoundW
theorem _root_.solution : Formalism.L2.SG.GGMirabolic.MirabolicBound :=
  mirabolicBound_of_steps baseProp stepOf blkFacts colFacts conjCol rowExists charOrth sepLemma
end PI.GGMirBoundW

-- Prove2me | solution 2 for GlobalTheory.T.termAmplitude_le_covolume_localAmplitudes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:33:20.024981+00:00
-- url     : https://prove2.me/submissions/2e73e2e4-458d-4f03-9884-850c108f163e

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeLeCovolumeLocalAmplitudes
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_67.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeLeCovolumeLocalAmplitudesStatement
import Theorems.hex_4d.hex_56.Thm_GlobalTheory_TypeAsm_factC_holds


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
theorem _root_.solution : GlobalTheory.TypeAsm.FactC := by
  first | exact @GlobalTheory.TypeAsm.factC_holds | exact GlobalTheory.TypeAsm.factC_holds | (intros; apply GlobalTheory.TypeAsm.factC_holds <;> assumption)
end _root_.GlobalTheory.T

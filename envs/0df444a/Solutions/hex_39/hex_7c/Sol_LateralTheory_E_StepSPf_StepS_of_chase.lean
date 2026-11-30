-- Prove2me | solution 1 for LateralTheory.E.StepSPf.StepS_of_chase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:52.340188+00:00
-- url     : https://prove2.me/submissions/e28c4175-f24f-43d5-afae-157e50d6b53c

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_ff.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase_StepSOfChase
import Theorems.hex_c8.hex_a2.Thm_LateralTheory_E_StepSPf_S_of_restr_chase
import Theorems.hex_96.hex_27.Thm_LateralTheory_E_StepSPf_restr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.StepSPf
namespace LateralTheory.E.StepSPf
theorem _root_.solution (hC : DiagramChase₂) : LateralTheory.E.ContStepPf.StepS := S_of_restr_chase restr hC
end LateralTheory.E.StepSPf

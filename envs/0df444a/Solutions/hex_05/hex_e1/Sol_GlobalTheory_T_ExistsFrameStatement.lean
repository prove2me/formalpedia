-- Prove2me | solution 1 for GlobalTheory.T.ExistsFrameStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:49:50.334546+00:00
-- url     : https://prove2.me/submissions/bde5bb54-c76c-4f3b-804b-e906d8e6bbbf

import Mathlib
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_5f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatementStatement
import Theorems.hex_27.hex_7b.Thm_GlobalTheory_DetHT_exFrameSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ExFrameSt := by
  first | exact @GlobalTheory.DetHT.exFrameSt_holds | exact GlobalTheory.DetHT.exFrameSt_holds | (intros; apply GlobalTheory.DetHT.exFrameSt_holds <;> assumption)
end _root_.GlobalTheory.T

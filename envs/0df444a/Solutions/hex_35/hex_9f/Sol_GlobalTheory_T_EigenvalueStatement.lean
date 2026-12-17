-- Prove2me | solution 1 for GlobalTheory.T.EigenvalueStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:40.868855+00:00
-- url     : https://prove2.me/submissions/22434d21-5648-4ac7-9952-8bfda3b70875

import Mathlib
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatement
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatementStatement
import Theorems.hex_11.hex_5b.Thm_GlobalTheory_EigDiff_eigSt_holds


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
theorem _root_.solution : EigSt := by
  first | exact @GlobalTheory.EigDiff.eigSt_holds | exact GlobalTheory.EigDiff.eigSt_holds | (intros; apply GlobalTheory.EigDiff.eigSt_holds <;> assumption)
end _root_.GlobalTheory.T

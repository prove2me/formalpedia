-- Prove2me | solution 1 for GlobalTheory.T.horizontal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:43.073497+00:00
-- url     : https://prove2.me/submissions/4da78752-a2b2-46b5-a2f2-da9df2a31714

import Mathlib
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalHolds
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_b4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalHoldsStatement
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_HorizProof_horizSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HorizSt := by
  first | exact @GlobalTheory.HorizProof.horizSt | exact GlobalTheory.HorizProof.horizSt | (intros; apply GlobalTheory.HorizProof.horizSt <;> assumption)
end _root_.GlobalTheory.T

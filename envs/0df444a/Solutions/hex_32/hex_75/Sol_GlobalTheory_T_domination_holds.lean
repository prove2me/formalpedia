-- Prove2me | solution 1 for GlobalTheory.T.domination_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:06:32.686434+00:00
-- url     : https://prove2.me/submissions/5c79576a-9267-4ae7-9d63-d7f78325228d

import Mathlib
import Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominationHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominationHoldsStatement
import Theorems.hex_39.hex_1c.Thm_GlobalTheory_DomModels_domSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef GlobalTheory.ShFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : DomSt := by
  first | exact @GlobalTheory.DomModels.domSt_holds | exact GlobalTheory.DomModels.domSt_holds | (intros; apply GlobalTheory.DomModels.domSt_holds <;> assumption)
end _root_.GlobalTheory.T

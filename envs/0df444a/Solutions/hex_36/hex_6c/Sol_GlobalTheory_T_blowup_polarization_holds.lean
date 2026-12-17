-- Prove2me | solution 1 for GlobalTheory.T.blowup_polarization_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:44.262148+00:00
-- url     : https://prove2.me/submissions/455f3273-1756-410b-b53f-e12e46e49648

import Mathlib
import Definitions.hex_1e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_33.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationHoldsStatement
import Theorems.hex_a8.hex_70.Thm_GlobalTheory_TorRef_blowPolSt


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
theorem _root_.solution : BlowPolSt := by
  first | exact @GlobalTheory.TorRef.blowPolSt | exact GlobalTheory.TorRef.blowPolSt | (intros; apply GlobalTheory.TorRef.blowPolSt <;> assumption)
end _root_.GlobalTheory.T

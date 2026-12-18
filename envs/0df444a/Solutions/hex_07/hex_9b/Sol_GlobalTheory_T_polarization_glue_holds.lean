-- Prove2me | solution 1 for GlobalTheory.T.polarization_glue_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:29.830052+00:00
-- url     : https://prove2.me/submissions/ac17dec9-57f2-4110-a1a7-a3c291b710c9

import Mathlib
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_60.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHoldsStatement
import Theorems.hex_3e.hex_52.Thm_GlobalTheory_TorRef_polGlueSt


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
theorem _root_.solution : PolGlueSt := by
  first | exact @GlobalTheory.TorRef.polGlueSt | exact GlobalTheory.TorRef.polGlueSt | (intros; apply GlobalTheory.TorRef.polGlueSt <;> assumption)
end _root_.GlobalTheory.T

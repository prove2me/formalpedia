-- Prove2me | solution 1 for GlobalTheory.T.polarisation_module_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:24:35.553814+00:00
-- url     : https://prove2.me/submissions/4c294700-bdf7-463f-bffb-36ea141ba68e

import Mathlib
import Definitions.hex_45.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatement
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_b9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatementStatement
import Theorems.hex_23.hex_71.Thm_GlobalTheory_PolarisationModuleProof_polarisationModule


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex.PolarisationModule := by
  first | exact @GlobalTheory.PolarisationModuleProof.polarisationModule | exact GlobalTheory.PolarisationModuleProof.polarisationModule | (intros; apply GlobalTheory.PolarisationModuleProof.polarisationModule <;> assumption)
end _root_.GlobalTheory.T

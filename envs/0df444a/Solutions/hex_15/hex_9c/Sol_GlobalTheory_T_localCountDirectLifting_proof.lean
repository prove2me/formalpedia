-- Prove2me | solution 1 for GlobalTheory.T.localCountDirectLifting_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:25:50.008721+00:00
-- url     : https://prove2.me/submissions/3c0985ca-c8d7-408a-a972-b5653c8c51ed

import Mathlib
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDirectLiftingProof
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDirectLiftingProofStatement
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
import Theorems.hex_60.hex_5e.Thm_GlobalTheory_Pass_LocCrysU_main
import Theorems.hex_06.hex_41.Thm_GlobalTheory_Pass_LocDirect_main
import Theorems.hex_c9.hex_dd.Thm_GlobalTheory_Pass_LocPush_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StepLocDirect := by
  first | exact @GlobalTheory.Pass.LocDirect.main | exact GlobalTheory.Pass.LocDirect.main | (intros; apply GlobalTheory.Pass.LocDirect.main <;> assumption)
end _root_.GlobalTheory.T

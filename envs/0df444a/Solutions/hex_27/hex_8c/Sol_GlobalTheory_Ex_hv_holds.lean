-- Prove2me | solution 1 for GlobalTheory.Ex.hv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:47.683757+00:00
-- url     : https://prove2.me/submissions/ac49bbb9-9724-47c8-8fe5-029bc28f6b47

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HvHolds
import Theorems.hex_3c.hex_bf.Thm_GlobalTheory_TestFibre_laws_all
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex
theorem _root_.solution : GlobalTheory.Ex.HV :=
  GlobalTheory.TestFibre.laws_all GlobalTheory.allSixLaws.1 GlobalTheory.allSixLaws.2.1
end GlobalTheory.Ex

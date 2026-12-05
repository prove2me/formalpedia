-- Prove2me | solution 1 for GlobalTheory.T.dualWeylWeightSpreadBound_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:36:04.244051+00:00
-- url     : https://prove2.me/submissions/2bc938a3-f8e8-4b3c-9bb1-d93f1ae08b2c

import Mathlib
import Definitions.hex_c4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylWeightSpreadBoundProof
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_a1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylWeightSpreadBoundProofStatement
import Theorems.hex_7a.hex_e1.Thm_GlobalTheory_LeviCut_nablaBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.LeviCut.NablaBdd := by
  first | exact @GlobalTheory.LeviCut.nablaBdd | exact GlobalTheory.LeviCut.nablaBdd | (intros; apply GlobalTheory.LeviCut.nablaBdd <;> assumption)

-- Prove2me | solution 1 for GlobalTheory.T.dualJumpRangeNegativeSignPlace_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:04.644161+00:00
-- url     : https://prove2.me/submissions/7206ef06-6e60-46e7-9823-4d57c8ae11fb

import Mathlib
import Definitions.hex_ff.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualJumpRangeNegativeSignPlaceProof
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualJumpRangeNegativeSignPlaceProofStatement
import Theorems.hex_5b.hex_d2.Thm_GlobalTheory_Pass_JumpDualStep_jumpDual_main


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
theorem _root_.solution : StepJumpDual := by
  first | exact @GlobalTheory.Pass.JumpDualStep.jumpDual_main | exact GlobalTheory.Pass.JumpDualStep.jumpDual_main | (intros; apply GlobalTheory.Pass.JumpDualStep.jumpDual_main <;> assumption)
end _root_.GlobalTheory.T

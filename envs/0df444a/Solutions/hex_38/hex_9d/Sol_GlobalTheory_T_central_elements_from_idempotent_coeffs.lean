-- Prove2me | solution 1 for GlobalTheory.T.central_elements_from_idempotent_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:56.62594+00:00
-- url     : https://prove2.me/submissions/dfa9ed13-c2af-456c-875f-4d438bf1f326

import Mathlib
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralElementsFromIdempotentCoeffs
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_c2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralElementsFromIdempotentCoeffsStatement
import Theorems.hex_e9.hex_d1.Thm_GlobalTheory_Pass_CentralStep_main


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
theorem _root_.solution : StepCentral := by
  first | exact @GlobalTheory.Pass.CentralStep.main | exact GlobalTheory.Pass.CentralStep.main | (intros; apply GlobalTheory.Pass.CentralStep.main <;> assumption)
end _root_.GlobalTheory.T

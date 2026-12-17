-- Prove2me | solution 1 for GlobalTheory.T.torus_form_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:31.471783+00:00
-- url     : https://prove2.me/submissions/6ca457fc-6bbc-4076-94b8-dc6b2999c144

import Mathlib
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFormStatementHolds
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFormStatementHoldsStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_96.hex_a4.Thm_GlobalTheory_TorusFormPf_torusForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TorusForm := by
  first | exact @GlobalTheory.TorusFormPf.torusForm | exact GlobalTheory.TorusFormPf.torusForm | (intros; apply GlobalTheory.TorusFormPf.torusForm <;> assumption)
end _root_.GlobalTheory.T

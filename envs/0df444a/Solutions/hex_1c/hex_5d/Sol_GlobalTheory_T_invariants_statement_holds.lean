-- Prove2me | solution 1 for GlobalTheory.T.invariants_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:15:07.690455+00:00
-- url     : https://prove2.me/submissions/fa439f6b-155b-4b52-a02f-c17484b5922e

import Mathlib
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_57.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHoldsStatement
import Theorems.hex_92.hex_03.Thm_GlobalTheory_invariants_of_field_of_norms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.InvariantsGenerators.H0InvariantsTheorem D HW F := by
  first | exact @GlobalTheory.invariants_of_field_of_norms | exact GlobalTheory.invariants_of_field_of_norms | (intros; apply GlobalTheory.invariants_of_field_of_norms <;> assumption)
end _root_.GlobalTheory.T

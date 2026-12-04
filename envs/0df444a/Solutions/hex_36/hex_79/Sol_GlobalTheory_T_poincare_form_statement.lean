-- Prove2me | solution 1 for GlobalTheory.T.poincare_form_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:11:54.238212+00:00
-- url     : https://prove2.me/submissions/ddf585de-ab3d-4a2d-ab96-09cd70daa7b9

import Mathlib
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatement
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Theorems.hex_83.hex_c9.Thm_GlobalTheory_poincareForm_normalCrossings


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.PoincareFormStatement := by
  first | exact @GlobalTheory.poincareForm_normalCrossings | exact GlobalTheory.poincareForm_normalCrossings | (intros; apply GlobalTheory.poincareForm_normalCrossings <;> assumption)
end _root_.GlobalTheory.T

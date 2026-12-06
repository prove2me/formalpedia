-- Prove2me | solution 3 for GlobalTheory.T.smith_normal_form_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:45.985595+00:00
-- url     : https://prove2.me/submissions/30ad7c92-58b0-46da-a3b3-9f04f017b5bb

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExists
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Theorems.hex_52.hex_dc.Thm_GlobalTheory_CompanionTheory_InertSmith_smith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Smith := by
  first | exact @GlobalTheory.CompanionTheory.InertSmith.smith | exact GlobalTheory.CompanionTheory.InertSmith.smith | (intros; apply GlobalTheory.CompanionTheory.InertSmith.smith <;> assumption)
end _root_.GlobalTheory.T

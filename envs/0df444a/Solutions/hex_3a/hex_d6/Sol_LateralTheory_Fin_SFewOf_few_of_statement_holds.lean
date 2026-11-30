-- Prove2me | solution 1 for LateralTheory.Fin.SFewOf.few_of_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:46.373514+00:00
-- url     : https://prove2.me/submissions/a39da64d-4d86-48e8-8705-bd0f9674cbe8

import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Definitions.hex_7e.hex_ac.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSFewOf
import Theorems.hex_0d.hex_0e.Thm_LateralTheory_Q_SFewOfCut_sFewOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SFewOf
namespace LateralTheory.Fin.SFewOf
theorem _root_.solution : UpperTheory.V.ZK.SFewOf := by
  apply LateralTheory.Q.SFewOfCut.sFewOf
end LateralTheory.Fin.SFewOf

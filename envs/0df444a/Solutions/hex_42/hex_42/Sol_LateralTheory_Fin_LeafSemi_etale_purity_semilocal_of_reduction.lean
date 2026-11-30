-- Prove2me | solution 1 for LateralTheory.Fin.LeafSemi.etale_purity_semilocal_of_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:17.114622+00:00
-- url     : https://prove2.me/submissions/d6bd8859-ef1f-4679-8f51-9f1ce0150ab2

import Definitions.hex_7e.hex_13.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSemiPf
import Definitions.hex_96.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafSemi
import Theorems.hex_a9.hex_d6.Thm_LateralTheory_CohomologicalPurity_LeafSemi_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafSemi
namespace LateralTheory.Fin.LeafSemi
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafSemi := by
  apply LateralTheory.CohomologicalPurity.LeafSemi_of
end LateralTheory.Fin.LeafSemi

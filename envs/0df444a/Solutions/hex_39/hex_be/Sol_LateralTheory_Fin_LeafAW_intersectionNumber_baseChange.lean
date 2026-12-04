-- Prove2me | solution 1 for LateralTheory.Fin.LeafAW.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:11:14.357764+00:00
-- url     : https://prove2.me/submissions/e32b959e-0d42-4ce5-971f-3ed1df79b3d3

import Definitions.hex_79.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutFin
import Definitions.hex_55.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafAW
import Theorems.hex_f8.hex_fc.Thm_LateralTheory_Fin_LeafAW_etale_purity_aw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafAW
namespace LateralTheory.Fin.LeafAW
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafAW := etale_purity_aw
end LateralTheory.Fin.LeafAW

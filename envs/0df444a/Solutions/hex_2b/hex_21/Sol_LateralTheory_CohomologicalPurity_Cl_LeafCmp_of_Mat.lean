-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafCmp_of_Mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:52.324987+00:00
-- url     : https://prove2.me/submissions/34b90832-8ea1-4057-ac42-96c876b257bf

import Definitions.hex_ea.hex_ae.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfNb
import Definitions.hex_70.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfId
import Definitions.hex_6d.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfAll
import Theorems.hex_8b.hex_c0.Thm_LateralTheory_CohomologicalPurity_Cl_LeafCmpId_pf
import Theorems.hex_91.hex_2a.Thm_LateralTheory_CohomologicalPurity_Cl_LeafCmpNb_pf
import Theorems.hex_f7.hex_84.Thm_LateralTheory_CohomologicalPurity_Cl_LeafCmp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (hMat : LeafMat) : LeafCmp := LeafCmp_of hMat LeafCmpNb_pf LeafCmpId_pf
end LateralTheory.CohomologicalPurity.Cl

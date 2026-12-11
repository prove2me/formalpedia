-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.symmetric_level_clauses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:19:54.507473+00:00
-- url     : https://prove2.me/submissions/91a7af0d-41d8-4496-9e02-7022d98d2a87

import Definitions.hex_ad.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundHolds
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Definitions.hex_a6.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricLevelClausesHold
import Theorems.hex_40.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_Br_class_injective_holds
import Theorems.hex_a8.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_Br_forms_extend_holds
import Theorems.hex_67.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_holds
import Theorems.hex_62.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabiliser_bijective_holds
import Theorems.hex_10.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_Br_symmetric_clauses_of_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : ClassMapPropertiesOfSymmetricForms := symmetric_clauses_of_four class_injective_holds stabiliser_bijective_holds forms_extend_holds norm_bound_holds
end Formalism.L2.GlobalTheoryTheory.Br

-- Prove2me | solution 1 for LateralTheory.Fin.SRel.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:47.983612+00:00
-- url     : https://prove2.me/submissions/68ab8ff3-5ab5-4856-aa80-3fad7e070f82

import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Definitions.hex_90.hex_8a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSRel
import Theorems.hex_6b.hex_6d.Thm_LateralTheory_Fin_SRel_relation_statement_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SRel
namespace LateralTheory.Fin.SRel
theorem _root_.solution : UpperTheory.V.ZK.SRel := relation_statement_holds
end LateralTheory.Fin.SRel

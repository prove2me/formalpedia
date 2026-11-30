-- Prove2me | solution 1 for ReciprocityTheory.Cheb.statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:41.262716+00:00
-- url     : https://prove2.me/submissions/5a03860a-0dca-4aae-8dc1-c124efdb6c5f

import Definitions.hex_99.hex_2c.Def_ReciprocityTheory_Chebotarev_ExistsUnitOrderOfEq
import Definitions.hex_77.hex_2d.Def_ReciprocityTheory_Chebotarev_TendstoLogOneDivSubOne
import Definitions.hex_99.hex_4e.Def_ReciprocityTheory_Chebotarev_StatementHolds
import Theorems.hex_f1.hex_8a.Thm_ReciprocityTheory_Cheb_cross
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_Cheb_cyc_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Cheb
namespace ReciprocityTheory.Cheb
theorem _root_.solution : Statement := cross cyc_holds
end ReciprocityTheory.Cheb

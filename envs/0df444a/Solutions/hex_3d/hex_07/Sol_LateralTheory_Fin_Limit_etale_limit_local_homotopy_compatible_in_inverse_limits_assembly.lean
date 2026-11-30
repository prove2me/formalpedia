-- Prove2me | solution 1 for LateralTheory.Fin.Limit.etale_limit_local_homotopy_compatible_in_inverse_limits_assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:31.653255+00:00
-- url     : https://prove2.me/submissions/4d449d8d-1777-446b-b2b8-0e442dae658e

import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
import Definitions.hex_c8.hex_e7.Def_Development_EtaleCohomology_KummerTheory_LimLHPf
import Definitions.hex_c5.hex_64.Def_Development_EtaleCohomology_KummerTheory_LimAssemblePf
import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_38.hex_95.Def_Development_EtaleCohomology_KummerTheory_FinLimit
import Theorems.hex_b5.hex_12.Thm_LateralTheory_KummerTheory_LimLHPf_LimLH_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Limit
namespace LateralTheory.Fin.Limit
theorem _root_.solution : LateralTheory.KummerTheory.LimLH := by
  apply LateralTheory.KummerTheory.LimLHPf.LimLH_of
end LateralTheory.Fin.Limit

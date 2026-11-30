-- Prove2me | solution 1 for LateralTheory.Fin.InjSlice.etale_forget_preservesInjectiveObjects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:05.423178+00:00
-- url     : https://prove2.me/submissions/56588259-1065-424f-b055-f6f791e0893a

import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf
import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_42.hex_2e.Def_Development_EtaleCohomology_KummerTheory_FinInjSlice
import Theorems.hex_5f.hex_d1.Thm_LateralTheory_KummerTheory_ForgetInj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.InjSlice
namespace LateralTheory.Fin.InjSlice
theorem _root_.solution : LateralTheory.KummerTheory.ForgetInj := by
  apply LateralTheory.KummerTheory.ForgetInj_of
end LateralTheory.Fin.InjSlice

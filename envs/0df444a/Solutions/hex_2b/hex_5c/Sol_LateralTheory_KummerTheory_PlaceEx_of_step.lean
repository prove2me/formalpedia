-- Prove2me | solution 1 for LateralTheory.KummerTheory.PlaceEx_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:26.593069+00:00
-- url     : https://prove2.me/submissions/76735129-2751-4588-b88a-57fba564b18f

import Definitions.hex_16.hex_f6.Def_Development_EtaleCohomology_KummerTheory_PlaceExPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
import Theorems.hex_b9.hex_68.Thm_LateralTheory_KummerTheory_PlaceZorn_of
import Theorems.hex_6e.hex_ca.Thm_LateralTheory_KummerTheory_PlaceEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.KummerTheory
theorem _root_.solution (h : LateralTheory.KummerTheory.PlaceStep) : LateralTheory.KummerTheory.PlaceEx :=
  LateralTheory.KummerTheory.PlaceEx_of LateralTheory.KummerTheory.PlaceZorn_of h
end LateralTheory.KummerTheory

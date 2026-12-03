-- Prove2me | solution 1 for LateralTheory.Fin.AdicDeg.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:43.950221+00:00
-- url     : https://prove2.me/submissions/9094b8c6-e286-45ed-821f-ac2ad1ffaf62

import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
import Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_70.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinAdicDeg
import Theorems.hex_a8.hex_c1.Thm_LateralTheory_Fin_AdicDeg_etale_adic_degree_bound_of_adic_finiteness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.AdicDeg
namespace LateralTheory.Fin.AdicDeg
theorem _root_.solution : LateralTheory.KummerTheory.AdicDeg := etale_adic_degree_bound_of_adic_finiteness
end LateralTheory.Fin.AdicDeg

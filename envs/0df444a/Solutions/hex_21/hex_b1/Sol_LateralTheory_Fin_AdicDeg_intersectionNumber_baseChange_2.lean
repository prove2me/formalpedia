-- Prove2me | solution 2 for LateralTheory.Fin.AdicDeg.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T04:06:24.669393+00:00
-- url     : https://prove2.me/submissions/e4360988-234d-4681-a049-66f2173036e7

import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
import Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_70.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinAdicDeg
import Theorems.hex_b5.hex_24.Thm_LateralTheory_KummerTheory_AdicLim_of_fin
import Theorems.hex_85.hex_7f.Thm_LateralTheory_KummerTheory_AdicDeg_of
import Theorems.hex_47.hex_26.Thm_LateralTheory_KummerTheory_AdicAlg_of
import Theorems.hex_8b.hex_70.Thm_LateralTheory_EWeil_AdicFinPf_AdicFin_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.AdicDeg
theorem _root_.solution : LateralTheory.KummerTheory.AdicDeg := by
  first
  | exact (LateralTheory.KummerTheory.AdicDeg_of (LateralTheory.KummerTheory.AdicLim_of_fin LateralTheory.EWeil.AdicFinPf.AdicFin_of) LateralTheory.KummerTheory.AdicAlg_of)
  | (intros; exact (LateralTheory.KummerTheory.AdicDeg_of (LateralTheory.KummerTheory.AdicLim_of_fin LateralTheory.EWeil.AdicFinPf.AdicFin_of) LateralTheory.KummerTheory.AdicAlg_of))
  | (apply LateralTheory.EWeil.AdicFinPf.AdicFin_of <;> first | assumption | infer_instance)

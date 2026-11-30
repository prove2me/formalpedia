-- Prove2me | solution 1 for LateralTheory.Fix.Stalk.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:39.385926+00:00
-- url     : https://prove2.me/submissions/78bbf6d9-7f28-4ef2-a245-92cd19fe09ca

import Definitions.hex_ea.hex_bf.Def_Development_EtaleCohomology_KummerTheory_StalkPf
import Definitions.hex_a1.hex_46.Def_Development_EtaleCohomology_KummerTheory_ResNegZero
import Definitions.hex_b1.hex_45.Def_Development_EtaleCohomology_KummerTheory_PrimIsPrimitiveRoot
import Definitions.hex_76.hex_6d.Def_Development_EtaleCohomology_KummerTheory_EtaleNormalizedFreeChainsDifferentialOneZeroEqZe
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
import Definitions.hex_14.hex_61.Def_Development_EtaleCohomology_KummerTheory_ShSectPf
import Definitions.hex_c1.hex_95.Def_Development_EtaleCohomology_KummerTheory_FixStalk
import Theorems.hex_f1.hex_53.Thm_LateralTheory_KummerTheory_Cls0_of
import Theorems.hex_53.hex_68.Thm_LateralTheory_KummerTheory_OneEx_of
import Theorems.hex_c0.hex_84.Thm_LateralTheory_KummerTheory_PrimTors_of
import Theorems.hex_eb.hex_9f.Thm_LateralTheory_KummerTheory_Sec0Ex_of
import Theorems.hex_bd.hex_28.Thm_LateralTheory_KummerTheory_SecSH_of
import Theorems.hex_35.hex_b2.Thm_LateralTheory_KummerTheory_ShSectPf_ShSect_of
import Theorems.hex_41.hex_70.Thm_LateralTheory_KummerTheory_Stalk_of
import Theorems.hex_2a.hex_61.Thm_LateralTheory_KummerTheory_TwRes0_of
import Theorems.hex_cd.hex_c3.Thm_LateralTheory_KummerTheory_TwSec_of
import Theorems.hex_75.hex_bb.Thm_LateralTheory_KummerTheory_etale_kummer_degree_zero_cohomology_of_twist_section_class_and_root_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.Fix.Stalk
theorem _root_.solution : LateralTheory.KummerTheory.Stalk := by
  have hT : LateralTheory.KummerTheory.TwSec :=
    LateralTheory.KummerTheory.TwSec_of LateralTheory.KummerTheory.PrimTors_of
      (LateralTheory.KummerTheory.SecSH_of LateralTheory.KummerTheory.ShSectPf.ShSect_of)
  exact LateralTheory.KummerTheory.Stalk_of
    (LateralTheory.KummerTheory.etale_kummer_degree_zero_cohomology_of_twist_section_class_and_root_ex hT (LateralTheory.KummerTheory.Cls0_of hT)
      (LateralTheory.KummerTheory.OneEx_of hT LateralTheory.KummerTheory.TwRes0_of LateralTheory.KummerTheory.Sec0Ex_of))
end LateralTheory.Fix.Stalk

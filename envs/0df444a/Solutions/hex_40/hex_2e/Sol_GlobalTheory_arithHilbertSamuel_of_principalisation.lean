-- Prove2me | solution 1 for GlobalTheory.arithHilbertSamuel_of_principalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:01:19.83829+00:00
-- url     : https://prove2.me/submissions/8cd47e43-0a5d-4e11-9b1a-bbf5d9b29605

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_de.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleArithHilbertSamuelOfPrincipalisationStatement
import Definitions.hex_cc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelNefOfAmpleStatement
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPullOfPrincipalisation
import Definitions.hex_fa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArCalcOfPrincipalisation
import Definitions.hex_19.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelOfPrincipalisation
import Theorems.hex_fd.hex_49.Thm_GlobalTheory_MixHt_arCalc_of_principalisation
import Theorems.hex_07.hex_03.Thm_GlobalTheory_SemiPullAll_semiPull_of_principalisation
import Theorems.hex_42.hex_08.Thm_GlobalTheory_T_ampleArithHilbertSamuel_of_principalisation
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_T_arithHilbertSamuel_nef_of_ample


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.Principalisation → GlobalTheory.Published.ArithHilbertSamuel :=
  fun h => GlobalTheory.T.arithHilbertSamuel_nef_of_ample (GlobalTheory.MixHt.arCalc_of_principalisation h) (GlobalTheory.T.ampleArithHilbertSamuel_of_principalisation h)
    (GlobalTheory.SemiPullAll.semiPull_of_principalisation h)
end GlobalTheory

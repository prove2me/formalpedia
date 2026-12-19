-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.congFinG_of_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T05:59:17.950241+00:00
-- url     : https://prove2.me/submissions/6c117746-e2cd-4143-8c89-703327418c4f

import Definitions.hex_8b.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_NotApartOfOverPair
import Definitions.hex_4c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsEllType
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
import Definitions.hex_b5.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_CongFinOddOfLvLac
import Theorems.hex_70.hex_b9.Thm_UpperTheory_Gal_Int_Cong_ellSt_holds
import Theorems.hex_e8.hex_53.Thm_UpperTheory_Gal_Int_Cong_congFinG_of_step
import Theorems.hex_3b.hex_fd.Thm_UpperTheory_Gal_Int_Cong_stepSt_of_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution (H : WtLacEx) : CongFinG := congFinG_of_step (stepSt_of_ex ellSt_holds H)
end UpperTheory.Gal.Int.Cong

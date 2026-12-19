-- Prove2me | solution 1 for UpperTheory.Lit.Car.dualR_of_cbcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T10:08:45.502871+00:00
-- url     : https://prove2.me/submissions/8768f7b7-63f1-43de-88dd-5880e62aacd4

import Definitions.hex_30.hex_3d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_MemOfInduces
import Definitions.hex_66.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CbcCOfCbcc
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_DualROfCbcc
import Theorems.hex_80.hex_40.Thm_UpperTheory_Lit_Car_dualR_of_wbc
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ad.hex_9f.Thm_UpperTheory_V_Z_Bc_wbc_of_cbcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
namespace UpperTheory.Lit.Car
theorem _root_.solution (hC : UpperTheory.V.Z.Bc.CBCc) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hGK : GlobalTheory.Published.GelfandKazhdanDual)
    (hP : GlobalTheory.Published.GaloisRepOfPolarizedPair) (hB : GlobalTheory.Published.DeRhamPotSemistable) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : DualR :=
  dualR_of_wbc (UpperTheory.V.Z.Bc.wbc_of_cbcc hC) hF hGK hP hB hL hJ
end UpperTheory.Lit.Car

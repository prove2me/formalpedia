-- Prove2me | solution 1 for UpperTheory.CBC.SConjSpaceCAux.ad_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:29:38.179809+00:00
-- url     : https://prove2.me/submissions/c7a1fd34-9c1c-4459-b157-ec2088781eb3

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_ae.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliOperatorAlgebraStableUnderComplexConj
import Definitions.hex_cc.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceC
import Theorems.hex_2f.hex_d9.Thm_UpperTheory_CBC_SConjSpaceCAux_pInf_sInf
import Theorems.hex_e8.hex_54.Thm_UpperTheory_CBC_SConjSpaceCAux_pFin_sInf
import Theorems.hex_56.hex_d2.Thm_UpperTheory_CBC_SConjSpaceCAux_pInf_sFin
import Theorems.hex_80.hex_6c.Thm_UpperTheory_CBC_SConjSpaceCAux_pFin_sFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceCAux
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace UpperTheory.CBC.SConjSpaceCAux
theorem _root_.solution (x : Ad E) : x = sInf E (pInf E x) + sFin E (pFin E x) :=
  ad_ext (by rw [map_add, pInf_sInf, pInf_sFin, add_zero]) (by rw [map_add, pFin_sInf, pFin_sFin, zero_add])
end UpperTheory.CBC.SConjSpaceCAux

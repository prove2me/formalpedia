-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.bundle_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:49.38052+00:00
-- url     : https://prove2.me/submissions/5d2939ab-0021-4ab5-bff6-35905816a502

import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleOfRows
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_02.hex_7c.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_sep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_89.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sep
import Theorems.hex_ed.hex_01.Thm_Formalism_IndefR_Cx_CxCore_wf
import Theorems.hex_6b.hex_30.Thm_Formalism_IndefR_Links_complex_data_conditions_base_level_of_primitive_links
import Theorems.hex_f6.hex_a9.Thm_Formalism_IndefR_Links_primRows3_data
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigTop.Fun
theorem _root_.solution : Bundle := by
  intro D L hT Gi Gl Kc Y cX ex Csz p hp
  have hR := Formalism.IndefR.Links.complex_data_conditions_base_level_of_primitive_links hp.ok hp.sep p.charW hp.prim
  exact ⟨hR.wf false, Formalism.IndefR.Links.primRows3 hp.ok hp.sep p.R p.F p.charW hp.prim,
    Formalism.IndefR.Links.primRows3_data hp.ok hp.sep p.charW hp.prim⟩
end GlobalTheory.BigTop.Fun

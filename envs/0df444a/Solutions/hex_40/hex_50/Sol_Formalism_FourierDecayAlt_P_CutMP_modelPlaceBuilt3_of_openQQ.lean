-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt3_of_openQQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:37.213697+00:00
-- url     : https://prove2.me/submissions/dc5dc8d5-032a-4381-86c2-ddada9745ee7

import Definitions.hex_d2.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQCore
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_37.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLam
import Definitions.hex_f8.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAdm
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Theorems.hex_88.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt3_of_leavesQQ
import Theorems.hex_77.hex_4b.Thm_Formalism_FourierDecayAlt_Final_ma_modelFrameAn
import Theorems.hex_64.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_admissible_in_truncation_holds
import Theorems.hex_58.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_bessel_eigenvalue_equation_holds
import Theorems.hex_84.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_coefficient_vector_preserves_form
import Theorems.hex_60.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutMP_cutoff_transport_to_model
import Theorems.hex_79.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_eigenvalue_configuration_interlaces
import Theorems.hex_84.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_regularity_smooth_forms_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (h3 : GaugeExistsQQ) (h7 : EnergyTr) (h9 : EnergyReal) (h10 : JDecayTrQQ)
    (h11 : JAdjTrQQ) : ModelPlaceBuilt3 :=
  modelPlaceBuilt3_of_leavesQQ Formalism.FourierDecayAlt.Final.ma_modelFrameAn eigenvalue_configuration_interlaces admissible_in_truncation_holds h3
    regularity_smooth_forms_holds coefficient_vector_preserves_form bessel_eigenvalue_equation_holds h7 cutoff_transport_to_model h9 h10 h11
end Formalism.FourierDecayAlt.P.CutMP

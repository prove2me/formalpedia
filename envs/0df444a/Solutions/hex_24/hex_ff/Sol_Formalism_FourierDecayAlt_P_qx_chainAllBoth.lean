-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qx_chainAllBoth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:47:17.477153+00:00
-- url     : https://prove2.me/submissions/bc43b756-b3e0-48d5-bd05-063d40cbc31e

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_1f.hex_37.Thm_Formalism_FourierDecayAlt_P_chain_descent_relation
import Theorems.hex_83.hex_c7.Thm_Formalism_FourierDecayAlt_P_chain_recursion_from_single_descent
import Theorems.hex_3a.hex_b9.Thm_Formalism_FourierDecayAlt_P_family_operators
import Theorems.hex_c2.hex_40.Thm_Formalism_FourierDecayAlt_P_operator_preserves_fusion_forms
import Theorems.hex_38.hex_02.Thm_Formalism_FourierDecayAlt_P_restriction_good_family
import Theorems.hex_dc.hex_b3.Thm_Formalism_FourierDecayAlt_P_restriction_mem
import Theorems.hex_0f.hex_6a.Thm_Formalism_FourierDecayAlt_P_transfer_linear_local
import Theorems.hex_b3.hex_18.Thm_Formalism_FourierDecayAlt_P_weyl_level_element_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.ChainAll ∧ Formalism.FourierDecayAlt.Q.CVv :=
  chain_recursion_from_single_descent chain_descent_relation restriction_mem restriction_good_family family_operators
    operator_preserves_fusion_forms transfer_linear_local weyl_level_element_properties
end Formalism.FourierDecayAlt.P

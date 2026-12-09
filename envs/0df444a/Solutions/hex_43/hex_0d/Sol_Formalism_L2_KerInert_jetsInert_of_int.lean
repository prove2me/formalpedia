-- Prove2me | solution 1 for Formalism.L2.KerInert.jetsInert_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:37:46.680881+00:00
-- url     : https://prove2.me/submissions/092cccd4-5a54-48de-a28e-92d21e862717

import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
import Theorems.hex_19.hex_d9.Thm_Formalism_L2_KerInert_JetsModel_epsilon_unit
import Theorems.hex_a3.hex_d3.Thm_Formalism_L2_KerInert_JetsModel_integral_model_exists
import Theorems.hex_3b.hex_99.Thm_Formalism_L2_KerInert_JetIntegrality_log_derivative_integral
import Theorems.hex_48.hex_0e.Thm_Formalism_L2_KerInert_jetsInert_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution : IntInert → OrthBasisExists → PhiJetInt → JetsInert :=
  fun hInt hOB hPJ => jetsInert_of hInt hOB JetsModel.integral_model_exists JetIntegrality.log_derivative_integral
    JetsModel.epsilon_unit hPJ
end Formalism.L2.KerInert

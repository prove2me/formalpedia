-- Prove2me | solution 1 for GlobalTheory.T.pointwiseBound_discreteSeries_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:48:23.582137+00:00
-- url     : https://prove2.me/submissions/5f9ef93c-abbd-4697-be3f-3f0d2bb72336

import Mathlib
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficients
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_06.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficientsStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d4.hex_1d.Thm_GlobalTheory_BpDiscreteSeriesTwoInputs_pointwise_bound_discreteSeries
import Theorems.hex_0c.hex_14.Thm_GlobalTheory_CompanionTheory_WedgeEmb_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → ThmBpDS := by
  first | exact @GlobalTheory.BpDiscreteSeriesTwoInputs.pointwise_bound_discreteSeries | exact GlobalTheory.BpDiscreteSeriesTwoInputs.pointwise_bound_discreteSeries | (intros; apply GlobalTheory.BpDiscreteSeriesTwoInputs.pointwise_bound_discreteSeries <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:44:52.8372+00:00
-- url     : https://prove2.me/submissions/abb6b36d-5929-4cee-8ee7-840d2569b4ad

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_ef.hex_22.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Theorems.hex_ac.hex_0c.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_locQuad1_G_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_18.hex_09.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_locQuadGG_G_holds
import Theorems.hex_6a.hex_96.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuad1_G_holds
import Theorems.hex_74.hex_bb.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuadGG_G_holds
import Theorems.hex_42.hex_c9.Thm_Formalism_L2_S_Pv_ConvG_stepConvG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.S.Pv.ConvG
open scoped InnerProductSpace ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM
variable {D : D7}
namespace Formalism.L2.SG.RealObj.EnergyConvJ.BM
theorem _root_.solution (hI : CompanionTheory.Lime.BM.Inputs2) : StepConvG :=
  stepConvG_of (Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuadGG_G_holds hI) (Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuad1_G_holds hI)
end Formalism.L2.SG.RealObj.EnergyConvJ.BM

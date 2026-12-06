-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.stepConvG_jsz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:09:35.398845+00:00
-- url     : https://prove2.me/submissions/9f8582cf-1593-40a3-870b-42a7a3e1c041

import Mathlib
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_54.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjInInfinityXOfG
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Theorems.hex_14.hex_ad.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_threeDimData_inputs_of_besselMapUniq
import Theorems.hex_9f.hex_15.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) : Formalism.L2.S.Pv.ConvG.StepConvG :=
  stepConvG_holds (threeDimData_inputs_of_besselMapUniq hJ)
end Formalism.L2.SG.RealObj.EnergyConvJ

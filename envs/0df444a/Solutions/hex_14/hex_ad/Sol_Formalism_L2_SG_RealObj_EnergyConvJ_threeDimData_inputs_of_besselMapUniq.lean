-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.threeDimData_inputs_of_besselMapUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:25.023815+00:00
-- url     : https://prove2.me/submissions/aa42a675-700c-4c08-8e38-7e8b63c54932

import Mathlib
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_54.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjInInfinityXOfG
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Theorems.hex_ae.hex_54.Thm_Formalism_L2_SG_BesselDiscreteSeries_decInf
import Theorems.hex_1e.hex_9f.Thm_Formalism_MainNotions_BridgeCS3dClosed_inputs_of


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
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) : Formalism.FourierDecayAlt.ThreeDimData.Inputs :=
  Formalism.MainNotions.BridgeCS3dClosed.inputs_of Formalism.L2.SG.BesselDiscreteSeries.decInf hJ
end Formalism.L2.SG.RealObj.EnergyConvJ

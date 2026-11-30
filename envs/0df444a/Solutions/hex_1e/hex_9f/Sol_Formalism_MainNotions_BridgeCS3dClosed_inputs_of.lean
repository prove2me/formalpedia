-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCS3dClosed.inputs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T17:15:56.224737+00:00
-- url     : https://prove2.me/submissions/59b1908f-4d77-4f3d-817f-71e2df712fe0

import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Theorems.hex_da.hex_b6.Thm_Formalism_L2_SG_BesselDiscreteSeries_decLow
import Theorems.hex_c5.hex_28.Thm_Formalism_L2_SG_LitS_kFinSmooth_pi
import Theorems.hex_74.hex_01.Thm_Formalism_L2_SG_Pf_k_finite_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCS3dClosed
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.MainNotions.BridgeCS3dClosed
theorem _root_.solution (hDI : Formalism.FourierDecayAlt.ThreeDimData.DecInf) (hJ : PI.BesselMapUniq.BesselMapUniq) : Formalism.FourierDecayAlt.ThreeDimData.Inputs :=
  ⟨Formalism.L2.SG.BesselDiscreteSeries.decLow, hDI, Formalism.L2.SG.LitS.kFinSmooth_pi Formalism.L2.SG.Pf.k_finite_smooth, hJ⟩
end Formalism.MainNotions.BridgeCS3dClosed

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wuDecay_of_gap_jsz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:28.454599+00:00
-- url     : https://prove2.me/submissions/084bfb66-63e7-477a-b293-6bdf498acee7

import Mathlib
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Theorems.hex_d9.hex_32.Thm_Formalism_L2_SG_Pf_wuDecay_of_gap_scalar
import Theorems.hex_ae.hex_54.Thm_Formalism_L2_SG_BesselDiscreteSeries_decInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.Pf.WuDec
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hMU : PI.BesselMapUniq.BesselMapUniq) (hS : LocScalarStep) : WuDecayOfGap :=
  wuDecay_of_gap_scalar Formalism.L2.SG.BesselDiscreteSeries.decInf hMU hS
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IsTrueColumnDatum.of_forall_trueD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:25.725737+00:00
-- url     : https://prove2.me/submissions/78936667-3450-4251-9d85-5ee13da24227

import Mathlib
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
import Theorems.hex_45.hex_29.Thm_GlobalTheory_Core_Rk_trueD_iff_of_gap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.SG.PackageTie2 Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.ConcreteSettingExists
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
namespace GlobalTheory.Core.Rk
namespace IsTrueColumnDatum
theorem _root_.solution {Q : D7 → Prop} (hQ : ∀ D, TrueD D → Q D) {D : D7} (hD : IsTrueColumnDatum D) (h : GapHyp D) : Q D :=
  hQ D ((trueD_iff_of_gap h).2 hD)
end IsTrueColumnDatum
end GlobalTheory.Core.Rk

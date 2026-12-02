-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.slope_loss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:42.003922+00:00
-- url     : https://prove2.me/submissions/2f1c2f0b-1004-4ab4-93da-587b610f7c70

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_9b.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_stLoss
import Theorems.hex_22.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_Loss_slope_loss_lemma_of_losses
import Theorems.hex_3d.hex_62.Thm_Formalism_MainNotions_Lnk_lossF_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
open Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution : SlopeLoss := fun _ Fm Cb eL heL h1 h2 h3 hc =>
  slope_loss_lemma_of_losses Fm eL (Lnk.lossF_mono Fm heL (stLoss _ Fm Cb h1 h2 h3 hc))
end Formalism.L2.GlobalTheoryTheory.Loss

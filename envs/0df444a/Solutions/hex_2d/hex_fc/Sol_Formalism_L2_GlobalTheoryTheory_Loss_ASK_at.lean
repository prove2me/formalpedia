-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.ASK_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:15:52.266056+00:00
-- url     : https://prove2.me/submissions/01a15320-c878-472c-80e8-cc8fe8db0f1c

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_2b.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pb_sum_TTv
import Theorems.hex_9e.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pb_primes
import Theorems.hex_60.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pb_atD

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
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) :
    (ldAt X K C bo).ASK D.host.d (PsAt L) (SizeData₂.lifts D) (TTv D) = LocalQuadraticParts.ASK L := by
  unfold LD.ASK Formalism.LFunctionChainParameters.DeficitSplitLemmas.ASK LocalQuadraticParts.ASK
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [pb_sum_TTv]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [pb_primes X K Cr C bo H j hj t]
  show _ + Real.log (D.host.d : ℝ) * askAt ((ldAt X K C bo).Id j (t : D.R.A).val)
    ((ldAt X K C bo).at_ (t : D.R.A).val) D.host.d ((ldAt X K C bo).wd j (t : D.R.A).val) = _
  rw [pb_atD X K Cr C bo H j hj t]
end Formalism.L2.GlobalTheoryTheory.Loss

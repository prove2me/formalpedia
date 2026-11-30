-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.unitRule_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:41.110156+00:00
-- url     : https://prove2.me/submissions/d42a6ecc-b75d-4c86-97be-1a8f1bb9acb9

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime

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
theorem _root_.solution : UnitRule (ldAt X K C bo).W (ldAt X K C bo).below (ldAt X K C bo).l (PsAt L) (SizeData₂.lifts D)
    (ldAt X K C bo).gainW (ldAt X K C bo).tauW (ldAt X K C bo).gain (ldAt X K C bo).tau := by
  classical
  refine ⟨fun p hp => ?_, fun w _ _ => ⟨fun _ _ => rfl, rfl⟩, fun w hw hn => absurd hw hn⟩
  show ∑ w ∈ (PsAt L).filter (fun w => w = p), Real.log (w : ℝ) = Real.log p
  rw [Finset.filter_eq', if_pos hp, Finset.sum_singleton]
end Formalism.L2.GlobalTheoryTheory.Loss

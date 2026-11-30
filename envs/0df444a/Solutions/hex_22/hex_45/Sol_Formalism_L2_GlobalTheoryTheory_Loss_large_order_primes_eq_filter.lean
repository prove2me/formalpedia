-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.large_order_primes_eq_filter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:17.24539+00:00
-- url     : https://prove2.me/submissions/8e1f7d6a-7f58-475a-b993-3f343a0b0778

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_3e.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_cls
import Theorems.hex_bd.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_more
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
open Classical
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) (i : Fm.Ix x) : largeOrderResiduePrimes (Fm.L x i) = largeOrderResiduePrimes (Fm.L x i0) := by
  ext p
  unfold largeOrderResiduePrimes
  rw [Finset.mem_filter, Finset.mem_filter, Lnk.sc_eq Fm hx i i0, (pg_more hx i i0 p 0).2.2.1]
  unfold G.IsResidueClassZero
  rw [pg_cls i i0]
end Formalism.L2.GlobalTheoryTheory.Loss

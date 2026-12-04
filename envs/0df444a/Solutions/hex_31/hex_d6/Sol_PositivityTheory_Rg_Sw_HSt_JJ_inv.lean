-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.JJ_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:22.428435+00:00
-- url     : https://prove2.me/submissions/243f3867-6b6c-49f1-ab53-4a385dde78aa

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
import Theorems.hex_92.hex_44.Thm_PositivityTheory_Rg_Sw_HSt_JJ_mul_self
import Theorems.hex_b4.hex_fa.Thm_Formalism_TwoAdicCyclotomicDecomposition_ModelEmbedding_JJ_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : (JJ n)⁻¹ = -JJ n := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, JJ_mul_self, neg_neg]
end PositivityTheory.Rg.Sw.HSt

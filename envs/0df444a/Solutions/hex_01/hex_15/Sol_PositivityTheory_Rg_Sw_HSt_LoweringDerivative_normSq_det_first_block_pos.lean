-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.LoweringDerivative.normSq_det_first_block_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:32.892721+00:00
-- url     : https://prove2.me/submissions/f0821b3f-85e8-4152-ab5a-62ef60edb17c

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Theorems.hex_5d.hex_e6.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_det_first_block_ne_zero_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.LoweringDerivative
theorem _root_.solution {x : M2 n} (hx : InG x) : 0 < Complex.normSq (u1 x).det :=
  Complex.normSq_pos.mpr (det_first_block_ne_zero_group hx)
end PositivityTheory.Rg.Sw.HSt.LoweringDerivative

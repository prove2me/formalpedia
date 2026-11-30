-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.continuous_nbEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:30.874029+00:00
-- url     : https://prove2.me/submissions/9b7f03d3-81df-4c4c-b3b9-de7a7e7efa0b

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Theorems.hex_91.hex_81.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_mkG
import Theorems.hex_8d.hex_4f.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_herm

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
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.LocOpA
theorem _root_.solution : Continuous (nbEl (n := n)) := by
  unfold nbEl
  refine continuous_mkG ?_ _
  unfold nU
  exact Continuous.matrix_fromBlocks continuous_const continuous_herm continuous_const continuous_const
end PositivityTheory.Rg.Sw.AbsSt.LocOpA

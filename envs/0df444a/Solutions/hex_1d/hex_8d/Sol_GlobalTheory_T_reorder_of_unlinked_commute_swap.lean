-- Prove2me | solution 1 for GlobalTheory.T.reorder_of_unlinked_commute_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:04:56.515688+00:00
-- url     : https://prove2.me/submissions/48f70a9d-4bcd-4c6e-9410-c7039e781f55

import Mathlib
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_b2.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwapStatement
import Theorems.hex_e8.hex_6b.Thm_GlobalTheory_CompanionTheory_BZSegReorder_reorder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.LUnlinkedComm k → GlobalTheory.BZSeg.SwapProd k → GlobalTheory.BZSeg.Reorder k := by
  first | exact @GlobalTheory.CompanionTheory.BZSegReorder.reorder | exact GlobalTheory.CompanionTheory.BZSegReorder.reorder | (intros; apply GlobalTheory.CompanionTheory.BZSegReorder.reorder <;> assumption)
end _root_.GlobalTheory.T

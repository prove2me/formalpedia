-- Prove2me | solution 1 for GlobalTheory.T.finite_reindexing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:45:27.969794+00:00
-- url     : https://prove2.me/submissions/e6ad8e13-6559-4f46-ad87-36e187fb32ec

import Mathlib
import Definitions.hex_07.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteReindexing
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_43.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteReindexingStatement
import Theorems.hex_0f.hex_1b.Thm_GlobalTheory_CompanionTheory_SecReindex_reindex
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.Reindex := by
  first | exact @GlobalTheory.CompanionTheory.SecReindex.reindex | exact GlobalTheory.CompanionTheory.SecReindex.reindex | (intros; apply GlobalTheory.CompanionTheory.SecReindex.reindex <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.local_comparison_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:43:00.487474+00:00
-- url     : https://prove2.me/submissions/bfb3a79e-1383-4139-bafa-fc38cac75e9e

import Mathlib
import Definitions.hex_db.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonOf
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_25.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonOfStatement
import Theorems.hex_35.hex_9a.Thm_GlobalTheory_CompanionTheory_LocCompareHalves_locCompareOf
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
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.LocCompareOf := by
  first | exact @GlobalTheory.CompanionTheory.LocCompareHalves.locCompareOf | exact GlobalTheory.CompanionTheory.LocCompareHalves.locCompareOf | (intros; apply GlobalTheory.CompanionTheory.LocCompareHalves.locCompareOf <;> assumption)
end _root_.GlobalTheory.T

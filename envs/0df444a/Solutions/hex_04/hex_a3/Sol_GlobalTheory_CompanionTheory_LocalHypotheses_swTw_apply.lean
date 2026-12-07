-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalHypotheses.swTw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:45.833471+00:00
-- url     : https://prove2.me/submissions/6b9462bb-c933-42b5-b52e-8d56700914ff

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalHypotheses
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.LocalHypotheses
theorem _root_.solution (σ : H →* H) (y : H × H) : swTw σ y = (σ y.2, σ y.1) := rfl
end GlobalTheory.CompanionTheory.LocalHypotheses

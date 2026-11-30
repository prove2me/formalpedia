-- Prove2me | solution 1 for P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:11.640914+00:00
-- url     : https://prove2.me/submissions/33bbe106-d1a6-4b42-8328-7387d4b1bb09

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeightDiag
namespace MainStatements.WeightKernel.PWeightDiag
theorem _root_.solution (x : ℝ) : 0 ≤ θ x := bump.nonneg
end MainStatements.WeightKernel.PWeightDiag

-- Prove2me | solution 1 for MainStatements.WeightKernel.PSmoothSum.le_infty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:42.983846+00:00
-- url     : https://prove2.me/submissions/4c496637-3f2f-46e1-9e7c-6f8a0d20e90b

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_69.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PSmoothSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PSmoothSum
namespace MainStatements.WeightKernel.PSmoothSum
theorem _root_.solution (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
end MainStatements.WeightKernel.PSmoothSum

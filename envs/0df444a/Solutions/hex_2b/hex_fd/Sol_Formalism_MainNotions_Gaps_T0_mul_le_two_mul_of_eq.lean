-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.mul_le_two_mul_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:26:45.418107+00:00
-- url     : https://prove2.me/submissions/3de3a557-01f7-407e-85a0-66979076279a

import Definitions.hex_84.hex_0a.Def_Formalism_FilteredPoleLength_LocalDescentLevels_FourTermSumBoundOfParameters
import Definitions.hex_4b.hex_f2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QuotientParamNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution {κ F' T L : ℝ} (h : κ = F' + T * L - T) (hF : 0 ≤ F') (hT : T ≤ κ) :
    T * L ≤ 2 * κ := by linarith
end Formalism.MainNotions.Gaps.T0

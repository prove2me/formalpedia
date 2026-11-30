-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_shOn_apply_b626db1c6765
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:22.046127+00:00
-- url     : https://prove2.me/submissions/52ad89ae-66e9-4209-8669-7f444a931e69

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (τ : Fin d.f) (F : topSpace d) : shOn d τ F = shiftFl d τ F := rfl
end GroundTheory.Heights₂.Heights.TheoremB

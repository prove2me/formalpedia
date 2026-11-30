-- Prove2me | solution 1 for GlobalTheory.GraphIntertwiner.sumL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:48:26.188307+00:00
-- url     : https://prove2.me/submissions/ab26d463-5da4-4133-8e57-785ad811bcc0

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner
namespace GlobalTheory.GraphIntertwiner
theorem _root_.solution {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a : H →L[ℂ] H) (b : V →L[ℂ] V)
    (z : WithLp 2 (H × V)) :
    sumL a b z = WithLp.toLp 2 (a z.ofLp.1, b z.ofLp.2) := rfl
end GlobalTheory.GraphIntertwiner

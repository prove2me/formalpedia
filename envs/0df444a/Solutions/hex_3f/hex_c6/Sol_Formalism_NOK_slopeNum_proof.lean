-- Prove2me | solution 1 for Formalism.NOK.slopeNum_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:50.953354+00:00
-- url     : https://prove2.me/submissions/99eeee89-b67e-4cc7-ac6b-c661f453677a

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : SlopeNum := by
  refine ⟨fun l hl => ?_, by norm_num⟩
  have h1 : 0 < l - 1 := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith [sq_nonneg (l-13), mul_pos h1 h1, mul_pos (mul_pos h1 h1) h1, sq_nonneg l,
    mul_pos (mul_pos (mul_pos h1 h1) h1) h1]
end Formalism.NOK

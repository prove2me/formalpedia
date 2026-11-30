-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.lifting_bounds_of_theorem_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:19.625699+00:00
-- url     : https://prove2.me/submissions/e99cc226-3503-47ac-b76a-3880c301b46a

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
namespace Formalism.MainNotions
namespace JointEigenvalueBoundsFromAnyDatum
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm10 D :=
  fun hk => (h.1 hk).2.2.2
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions

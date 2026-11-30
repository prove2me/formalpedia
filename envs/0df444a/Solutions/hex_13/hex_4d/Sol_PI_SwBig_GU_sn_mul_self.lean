-- Prove2me | solution 1 for PI.SwBig.GU.sn_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:29:47.885337+00:00
-- url     : https://prove2.me/submissions/e23ef4cf-7c83-4e5a-a3c3-e43daebe82e1

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution (i : Fin (2 * r + k + 1)) : sn k r i * sn k r i = 1 := by
  unfold sn; split_ifs <;> norm_num
end PI.SwBig.GU

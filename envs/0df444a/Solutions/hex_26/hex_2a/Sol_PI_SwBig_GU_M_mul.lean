-- Prove2me | solution 1 for PI.SwBig.GU.M_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:02.04723+00:00
-- url     : https://prove2.me/submissions/bfbc0119-eca9-4a68-8020-97d966e570c8

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_9c.hex_dd.Thm_PI_SwBig_GU_sg_sg
import Theorems.hex_85.hex_c0.Thm_PI_SwBig_GU_mul_M_apply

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
theorem _root_.solution (f g : Fin (2 * r + k + 1) → ℂ) :
    M k r f * M k r g = diagonal (fun y => f (sg k r y) * g y) := by
  ext x y
  rw [mul_M_apply, diagonal_apply]
  simp only [M]
  by_cases h : x = y
  · subst h; simp [sg_sg]
  · have : x ≠ sg k r (sg k r y) := by rw [sg_sg]; exact h
    simp [h, this]
end PI.SwBig.GU

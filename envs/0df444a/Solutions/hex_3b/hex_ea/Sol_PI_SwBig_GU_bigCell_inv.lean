-- Prove2me | solution 1 for PI.SwBig.GU.bigCell_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:29.350127+00:00
-- url     : https://prove2.me/submissions/ec6230c6-3226-4df2-bab7-5bf82bee9a1d

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_26.hex_2a.Thm_PI_SwBig_GU_M_mul
import Theorems.hex_61.hex_c6.Thm_PI_SwBig_GU_bigCell_eq
import Theorems.hex_f2.hex_99.Thm_PI_SwBig_GU_tv_ne_zero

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
theorem _root_.solution {c : Fin r → ℂ} (hc : ∀ a, c a ≠ 0) :
    (bigCell k r c 1)⁻¹ = M k r (fun y => (tv k r c (sg k r y))⁻¹) ∧
    (bigCell k r c 1)⁻¹ * bigCell k r c 1 = 1 := by
  have h1 : bigCell k r c 1 * M k r (fun y => (tv k r c (sg k r y))⁻¹) = 1 := by
    rw [bigCell_eq, M_mul, ← diagonal_one]; congr 1; funext y
    exact mul_inv_cancel₀ (tv_ne_zero hc _)
  have h2 := Matrix.inv_eq_right_inv h1
  refine ⟨h2, ?_⟩
  rw [h2]; exact mul_eq_one_comm.mp h1
end PI.SwBig.GU

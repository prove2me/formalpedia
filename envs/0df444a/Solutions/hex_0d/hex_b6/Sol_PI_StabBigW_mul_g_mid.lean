-- Prove2me | solution 1 for PI.StabBigW.mul_g_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:38:27.946247+00:00
-- url     : https://prove2.me/submissions/1bab807a-5461-4b8f-9338-87ab15a55141

import Definitions.hex_19.hex_d3.Def_Formalism_PeriodIntegrals_StabBig
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_64.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LargeStabilizerInverse_GLeftInv
import Theorems.hex_92.hex_22.Thm_PI_StabBigW_wI_val
import Theorems.hex_01.hex_72.Thm_PI_StabBigW_g_mid_col
import Theorems.hex_41.hex_8e.Thm_PI_StabBigW_g_wI
import Theorems.hex_9f.hex_f4.Thm_PI_StabBigW_sum_mid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabBigW
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace PI.StabBigW
theorem _root_.solution (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (i : Fin (2 * r + k + 1)) (t : Fin (k + 1)) :
    (A * bigCell k r c μ) i (wI k r t) = ∑ s, A i (wI k r s) * μ s t := by
  have htl := t.isLt
  rw [Matrix.mul_apply, sum_mid]
  · simp only [g_wI]
  · intro m hm
    rw [g_mid_col c μ m (wI k r t) (by rw [wI_val]; omega) (by rw [wI_val]; omega) hm, mul_zero]
end PI.StabBigW

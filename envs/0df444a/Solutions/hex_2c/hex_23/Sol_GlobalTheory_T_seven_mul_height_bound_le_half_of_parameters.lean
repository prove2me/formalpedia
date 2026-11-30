-- Prove2me | solution 1 for GlobalTheory.T.seven_mul_height_bound_le_half_of_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:30.5988+00:00
-- url     : https://prove2.me/submissions/678aeaf6-ca01-4d05-a857-3113e18f4c14

import Mathlib
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SevenMulHeightBoundLeHalfOfParameters
import Mathlib
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SevenMulHeightBoundLeHalfOfParametersStatement
import Theorems.hex_72.hex_31.Thm_GlobalTheory_seven_mul_height_bound_le_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D T ρ PP κ b f r m k H TO Nb nW t : ℝ), 1 ≤ D → 0 < b → 1 ≤ f → 2 ≤ m → m ≤ k → r = k + m - 1 → 0 ≤ t → 0 ≤ κ → κ ≤ 4 * f * r * b → PP ^ 2 * D ^ 2 * k / m ≤ T → T ≤ TO → 4 * D + 4 ≤ T → ρ ≤ 3 * r * (f * (r * r * (2 * (T + D + 1)) / H + 2 * r * r * T * (2 / Real.sqrt b))) → TO * Nb * f ^ 2 * m ^ 2 * k * D * PP ≤ H → 2500 * r * (D + 1) ≤ TO → f * r * (r + 1) ≤ nW → (2 * f * m) ^ 4 * nW ≤ PP → PP ^ 3 * TO ^ 2 ≤ Real.sqrt b → TO * nW ≤ r + t → m * (t + 1) ≤ Nb → 7 * (D ^ 2 / T + D * ρ) * (PP * κ) ≤ b / 2 := by
  first | exact @GlobalTheory.seven_mul_height_bound_le_half | exact GlobalTheory.seven_mul_height_bound_le_half | (intros; apply GlobalTheory.seven_mul_height_bound_le_half <;> assumption)
end _root_.GlobalTheory.T

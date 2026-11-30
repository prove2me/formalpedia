-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.coord_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:05:19.492783+00:00
-- url     : https://prove2.me/submissions/1fc09d0e-6f28-4f78-93c7-e93f38ff3701

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_UltrametricLineBounds_norm_y_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {A B x y : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hM : 1 < M)
    (hx : M ≤ ‖x‖) (h : y ^ 2 = x ^ 3 + A * x + B) :
    y ≠ 0 ∧ ‖x / y‖ ≤ √(M⁻¹) ∧ ‖1 / y‖ ≤ √(M⁻¹) := by
  have hx1 : 1 < ‖x‖ := hM.trans_le hx
  have hx0 : 0 < ‖x‖ := by linarith
  have hM0 : 0 < M := by linarith
  have hy := norm_y_sq hA hB hx1 h
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : 0 < ‖x‖ ^ 3 := by positivity
    simp at hy
    linarith
  have hinv : ‖x‖⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 hx
  refine ⟨hy0, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩
  · rw [norm_div, div_pow, hy]
    refine le_trans (le_of_eq ?_) hinv
    field_simp
  · rw [norm_div, div_pow, hy, norm_one, one_pow, one_div]
    refine le_trans (inv_anti₀ hx0 ?_) hinv
    nlinarith [mul_pos hx0 hx0]
end GlobalTheory.UltrametricLineBounds

-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_sub_re_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:45.672029+00:00
-- url     : https://prove2.me/submissions/edee06e9-ab1c-4e8a-8ad6-810827526caa

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {μ : ℂ} {t : ℝ} (hμ : ‖μ - 1‖ ≤ t) (ht : t < 1) :
    μ ≠ 0 ∧ |Real.log ‖μ‖ - (μ - 1).re| ≤ t ^ 2 / (2 * (1 - t)) := by
  have h1 : ‖μ - 1‖ < 1 := hμ.trans_lt ht
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp at h1
  · have h := Complex.norm_log_one_add_sub_self_le h1
    rw [add_sub_cancel] at h
    have h2 : Real.log ‖μ‖ - (μ - 1).re = (Complex.log μ - (μ - 1)).re := by
      rw [Complex.sub_re (Complex.log μ), Complex.log_re]
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    have h0 := norm_nonneg (μ - 1)
    have h3 : (1 - ‖μ - 1‖)⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h4 : ‖μ - 1‖ ^ 2 ≤ t ^ 2 := by gcongr
    have h5 : 0 ≤ (1 - ‖μ - 1‖)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖μ - 1‖ ^ 2 * (1 - ‖μ - 1‖)⁻¹ / 2 ≤ t ^ 2 * (1 - t)⁻¹ / 2 := by gcongr
      _ = t ^ 2 / (2 * (1 - t)) := by
        have : (1 - t) ≠ 0 := by linarith
        field_simp
end GlobalTheory

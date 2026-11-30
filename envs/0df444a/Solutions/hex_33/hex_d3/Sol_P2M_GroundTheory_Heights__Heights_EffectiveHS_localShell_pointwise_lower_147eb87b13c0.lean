-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:09.685126+00:00
-- url     : https://prove2.me/submissions/73312c08-3137-41e1-b32f-28d905532be8

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (D : ℕ) {F σ q ε F₀ σ₀ τ : ℝ} (hF : 0 ≤ F) (hF' : F₀ - τ ≤ F)
    (hσl : 0 < σ₀ - τ) (hσ1 : σ₀ - τ ≤ σ) (hσ2 : σ ≤ σ₀ + τ) (hε : 0 < ε) :
    ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) *
        (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator
          (fun x => ENNReal.ofReal ((x ^ D)⁻¹)) q ≤
      ENNReal.ofReal (F * ((q * σ) ^ D)⁻¹ * extShell ε (q * σ)) := by
  unfold extShell
  by_cases hm : q ∈ Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))
  · have hσ : 0 < σ := lt_of_lt_of_le hσl hσ1
    have hq0 : 0 < q := lt_of_lt_of_le (div_pos (by positivity) (by linarith)) hm.1
    have hs : q * σ ∈ Icc (ε ^ 2 / 2) (ε ^ 2) := by
      have h1 := hm.1
      have h2 := hm.2
      rw [div_le_iff₀ (by linarith)] at h1
      rw [le_div_iff₀ (by linarith)] at h2
      constructor <;> nlinarith
    rw [indicator_of_mem hs, indicator_of_mem hm, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_mul' (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, mul_inv, mul_comm ((q ^ D)⁻¹), ← mul_assoc]
    have h1 : ((σ₀ + τ) ^ D)⁻¹ ≤ (σ ^ D)⁻¹ :=
      inv_anti₀ (pow_pos hσ D) (pow_le_pow_left₀ hσ.le hσ2 D)
    have h2 : (F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ ≤ F * (σ ^ D)⁻¹ :=
      (mul_le_mul_of_nonneg_right hF' (inv_nonneg.2 (pow_nonneg (by linarith) D))).trans (mul_le_mul_of_nonneg_left h1 hF)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · rw [indicator_of_notMem hm, mul_zero]
    simp
end GroundTheory.Heights₂.Heights.EffectiveHS

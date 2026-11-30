-- Prove2me | solution 1 for GlobalTheory.SubMeanBall.sub_mean_value_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:23.07667+00:00
-- url     : https://prove2.me/submissions/773ae1f8-5e4e-4e73-9f07-91d1e31df80b

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid
import Theorems.hex_6e.hex_15.Thm_GlobalTheory_SubMeanBall_measurePreserving_circleMap_smul
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_SubMeanBall_herm_smul_of_norm_one
import Theorems.hex_38.hex_79.Thm_GlobalTheory_SubMeanBall_circle_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall
namespace GlobalTheory.SubMeanBall
theorem _root_.solution : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (φ : (Fin g → ℂ) → ℂ) (r : ℝ),
    Hm.PosDef → Differentiable ℂ φ → 0 < r →
    ENNReal.ofReal (‖φ 0‖ ^ 2) * volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} ≤
      ∫⁻ w in {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2}, ENNReal.ofReal (‖φ w‖ ^ 2) := by
  intro g Hm φ r _ hφ _
  set B := {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} with hB
  set F : (Fin g → ℂ) → ENNReal := fun w => ENNReal.ofReal (‖φ w‖ ^ 2) with hF
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have hinv : ∀ θ : ℝ, ∫⁻ w in B, F (circleMap 0 1 θ • w) = ∫⁻ w in B, F w := by
    intro θ
    have hn : ‖circleMap (0:ℂ) 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    have hc : circleMap (0:ℂ) 1 θ ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn
    have hpre : (fun w : Fin g → ℂ => circleMap 0 1 θ • w) ⁻¹' B = B := by
      ext w; simp only [Set.mem_preimage, hB, Set.mem_setOf_eq]
      rw [herm_smul_of_norm_one Hm _ hn w]
    have hemb : MeasurableEmbedding (fun w : Fin g → ℂ => circleMap 0 1 θ • w) :=
      (MeasurableEquiv.smul₀ (circleMap 0 1 θ) hc).measurableEmbedding
    have h := (measurePreserving_circleMap_smul g θ).setLIntegral_comp_preimage_emb hemb F B
    rw [hpre] at h
    exact h
  have hmeas : AEMeasurable (Function.uncurry fun (w : Fin g → ℂ) (θ : ℝ) => F (circleMap 0 1 θ • w))
      ((volume.restrict B).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hc : Continuous (Function.uncurry fun (w : Fin g → ℂ) (θ : ℝ) => F (circleMap 0 1 θ • w)) :=
      ENNReal.continuous_ofReal.comp ((hφ.continuous.comp
        (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst)).norm.pow 2)
    exact hc.measurable.aemeasurable
  have key : ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (‖φ 0‖ ^ 2) * volume B) ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ w in B, F w := by
    calc ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (‖φ 0‖ ^ 2) * volume B)
        = ∫⁻ w in B, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖φ 0‖ ^ 2) := by
          rw [setLIntegral_const, mul_assoc]
      _ ≤ ∫⁻ w in B, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), F (circleMap 0 1 θ • w) :=
          lintegral_mono fun w => circle_bound φ hφ w
      _ = ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ w in B, F (circleMap 0 1 θ • w) :=
          lintegral_lintegral_swap hmeas
      _ = ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ w in B, F w :=
          lintegral_congr fun θ => hinv θ
      _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ w in B, F w := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioc, sub_zero, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 key
end GlobalTheory.SubMeanBall

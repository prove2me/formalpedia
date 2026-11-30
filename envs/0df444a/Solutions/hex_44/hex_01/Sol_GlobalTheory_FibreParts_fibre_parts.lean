-- Prove2me | solution 1 for GlobalTheory.FibreParts.fibre_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:07:36.947387+00:00
-- url     : https://prove2.me/submissions/4a89fdf1-f80c-435d-aa9b-6ead4bd2d71a

import Mathlib
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativeParts
import Theorems.hex_50.hex_97.Thm_GlobalTheory_FibreParts_lintegral_parts_balance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.FibreParts
namespace GlobalTheory.FibreParts
theorem _root_.solution : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (a G : ℝ) (φ : α → ℝ), AEMeasurable φ μ → ∫ x, φ x ∂μ = G → (ENNReal.ofReal |a| * ENNReal.ofReal |G| ≤ ∫⁻ x, ENNReal.ofReal |a| * ENNReal.ofReal |φ x| ∂μ) ∧ ((∫⁻ x, ENNReal.ofReal |a| * ENNReal.ofReal |φ x| ∂μ) ≠ ⊤ → (∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (φ x) + ENNReal.ofReal (-a) * ENNReal.ofReal (-φ x)) ∂μ) + (ENNReal.ofReal a * ENNReal.ofReal (-G) + ENNReal.ofReal (-a) * ENNReal.ofReal G) = (∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (-φ x) + ENNReal.ofReal (-a) * ENNReal.ofReal (φ x)) ∂μ) + (ENNReal.ofReal a * ENNReal.ofReal G + ENNReal.ofReal (-a) * ENNReal.ofReal (-G))) := by
  intro α _ μ a G φ hφ hG
  subst hG
  have habs : ∀ x, ENNReal.ofReal |φ x| = ‖φ x‖ₑ := fun x => by
    rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ⟨?_, fun hfin => ?_⟩
  · refine mul_le_mul_right ?_ _
    simp only [habs]
    rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm]
    exact enorm_integral_le_lintegral_enorm _
  · by_cases ha : a = 0
    · subst ha
      simp
    have hpos : ENNReal.ofReal |a| ≠ 0 := by
      simpa using ha
    have hint : Integrable φ μ := by
      refine ⟨hφ.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp only [habs] at hfin
      rw [lt_top_iff_ne_top]
      intro h
      exact hfin (by rw [h, ENNReal.mul_top hpos])
    have m1 : AEMeasurable (fun x => ENNReal.ofReal a * ENNReal.ofReal (φ x)) μ :=
      hφ.ennreal_ofReal.const_mul _
    have m2 : AEMeasurable (fun x => ENNReal.ofReal a * ENNReal.ofReal (-φ x)) μ :=
      hφ.neg.ennreal_ofReal.const_mul _
    rw [lintegral_add_left' m1, lintegral_add_left' m2]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have key := lintegral_parts_balance μ φ hint
    generalize (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = P at key ⊢
    generalize (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) = N at key ⊢
    generalize ENNReal.ofReal (-(∫ x, φ x ∂μ)) = M at key ⊢
    generalize ENNReal.ofReal (∫ x, φ x ∂μ) = Q at key ⊢
    generalize ENNReal.ofReal (-a) = B
    generalize ENNReal.ofReal a = A
    calc A * P + B * N + (A * M + B * Q) = A * (P + M) + B * (N + Q) := by ring
      _ = A * (N + Q) + B * (P + M) := by rw [key]
      _ = _ := by ring
end GlobalTheory.FibreParts

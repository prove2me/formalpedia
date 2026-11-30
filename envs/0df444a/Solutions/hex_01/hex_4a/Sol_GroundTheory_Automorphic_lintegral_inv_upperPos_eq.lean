-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_inv_upperPos_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:07:00.124263+00:00
-- url     : https://prove2.me/submissions/5033b161-c655-41ad-b4e2-c14c17195898

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_0f.hex_83.Thm_GroundTheory_Automorphic_measurable_iwasawaDelta_diagPos
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_b8.hex_74.Thm_GroundTheory_Automorphic_exists_map_diagUnipotentMul_withDensity_eq_smul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : upperPosSubgroup n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ b, f b ∂μB.inv =
        c * ∫⁻ a, (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) * ∫⁻ u, f (diagUnipotentMul (a, u)) ∂μN ∂μA := by
  obtain ⟨c, hc, h⟩ := exists_map_diagUnipotentMul_withDensity_eq_smul_inv μA μN μB
  refine ⟨c⁻¹, inv_ne_zero hc, fun f hf => ?_⟩
  have hB : μB.inv = c⁻¹ • map diagUnipotentMul ((μA.withDensity fun a =>
      (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)).prod μN) := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hm := hf.comp measurable_diagUnipotentMul
  rw [hB, lintegral_smul_measure, lintegral_map hf measurable_diagUnipotentMul,
    lintegral_prod (fun p => f (diagUnipotentMul p)) hm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_iwasawaDelta_diagPos
      (g := fun a => ∫⁻ u, f (diagUnipotentMul (a, u)) ∂μN) hm.lintegral_prod_right',
    ENNReal.smul_def, smul_eq_mul]
  rfl
end GroundTheory.Automorphic

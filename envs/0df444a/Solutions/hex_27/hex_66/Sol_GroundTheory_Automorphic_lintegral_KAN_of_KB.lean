-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_KAN_of_KB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:39.09267+00:00
-- url     : https://prove2.me/submissions/a00405c6-3f9e-4976-86a7-920fd423d87b

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_01.hex_4a.Thm_GroundTheory_Automorphic_lintegral_inv_upperPos_eq
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution {μG : Measure (GL n 𝕜)} [MeasurableSpace (unitaryGroup n 𝕜)]
    {μK : Measure (unitaryGroup n 𝕜)}
    (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure]
    (hKB : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ k, ∫⁻ b, f (Unitary.toUnits k * b) ∂μB.inv ∂μK) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ k, ∫⁻ a, (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) *
        ∫⁻ u, f (Unitary.toUnits k * a * u) ∂μN ∂μA ∂μK := by
  obtain ⟨c, hc, h⟩ := hKB
  obtain ⟨c2, hc2, h2⟩ := lintegral_inv_upperPos_eq μA μN μB
  refine ⟨c * c2, mul_ne_zero hc hc2, fun f hf => ?_⟩
  rw [h f hf]
  have hk : ∀ k : unitaryGroup n 𝕜, ∫⁻ b, f (Unitary.toUnits k * b) ∂μB.inv =
      c2 * ∫⁻ a, (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) *
        ∫⁻ u, f (Unitary.toUnits k * a * u) ∂μN ∂μA := by
    intro k
    rw [h2 (fun b : upperPosSubgroup n 𝕜 => f (Unitary.toUnits k * b))
      (hf.comp ((measurable_const_mul _).comp measurable_subtype_coe))]
    simp only [coe_diagUnipotentMul, mul_assoc]
  rw [lintegral_congr hk, lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, mul_assoc]
end GroundTheory.Automorphic

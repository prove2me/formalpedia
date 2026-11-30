-- Prove2me | solution 1 for Kyprianou.Ch05.weightedPoissonProjectionLinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:32:03.316281+00:00
-- url     : https://prove2.me/submissions/ac85386c-6bac-4b79-b3ee-25ba9db68a01

import Theorems.hex_69.hex_46.Thm_Kyprianou_Ch05_positiveWeightRestrictedIntegralEqV1
import Theorems.hex_a9.hex_ab.Thm_Kyprianou_Ch05_weightedIntegralLinearV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (μ : Measure (ℝ × E))
    (R : Set ℝ) (hR : MeasurableSet R)
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (hqpos : ∀ᵐ z ∂μ.restrict (R ×ˢ univ), 0 ≤ q z.2)
    (hrpos : ∀ᵐ z ∂μ.restrict (R ×ˢ univ), 0 ≤ r z.2)
    (hqfin : (∫⁻ z in R ×ˢ {y | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ) < ⊤)
    (hrfin : (∫⁻ z in R ×ˢ {y | 0 < r y}, ENNReal.ofReal (r z.2) ∂μ) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ z in R ×ˢ {y | 0 < a*q y+b*r y},
      ENNReal.ofReal (a*q z.2+b*r z.2) ∂μ).toReal =
      a*(∫⁻ z in R ×ˢ {y | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ).toReal +
      b*(∫⁻ z in R ×ˢ {y | 0 < r y}, ENNReal.ofReal (r z.2) ∂μ).toReal := by
  have h (p : E → ℝ) (hp : Measurable p) :
      (∫⁻ z in R ×ˢ {y | 0 < p y}, ENNReal.ofReal (p z.2) ∂μ) =
      ∫⁻ z in R ×ˢ (univ : Set E), ENNReal.ofReal (p z.2) ∂μ := by
    have he : R ×ˢ {y | 0 < p y} =
        (R ×ˢ (univ : Set E)) ∩ {z : ℝ × E | 0 < p z.2} := by
      ext z
      simp
    rw [he]
    exact Kyprianou.Ch05.positiveWeightRestrictedIntegralEqV1 μ _ (hR.prod MeasurableSet.univ)
      (fun z => p z.2) (hp.comp measurable_snd)
  rw [h q hq] at hqfin
  rw [h r hr] at hrfin
  rw [h (fun y => a*q y+b*r y) ((hq.const_mul a).add (hr.const_mul b)),h q hq,h r hr]
  exact Kyprianou.Ch05.weightedIntegralLinearV1 (μ.restrict (R ×ˢ univ))
    (fun z => q z.2) (fun z => r z.2) (hq.comp measurable_snd) (hr.comp measurable_snd)
    hqpos hrpos hqfin hrfin a b ha hb

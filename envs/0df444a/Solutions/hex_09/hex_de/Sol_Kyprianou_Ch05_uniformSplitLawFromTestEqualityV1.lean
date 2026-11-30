-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitLawFromTestEqualityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:04.44146+00:00
-- url     : https://prove2.me/submissions/0175a474-948a-461e-ba95-57f84bb009e3

import Theorems.hex_01.hex_5c.Thm_Kyprianou_Ch05_uniformSplitIndependentIntegralV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
/-- Uniform split law from bounded test equality. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V W Z Uunif : Omega → Real)
    (hV : Measurable V) (hW : Measurable W)
    (hZ : Measurable Z) (hU : Measurable Uunif)
    (hUniform : Measure.map Uunif P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hIndependent : ∀ (A : Set Real) (B : Set (Real × Real × Real)),
      MeasurableSet A → MeasurableSet B →
      P {w | Uunif w ∈ A ∧ (V w,W w,Z w) ∈ B} =
        P {w | Uunif w ∈ A} * P {w | (V w,W w,Z w) ∈ B})
    (hTest : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      (∫ w, f (V w,W w) ∂P) =
        ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P) :
    Measure.map (fun w => (V w,W w)) P =
      Measure.map (fun w => ((1-Uunif w)*Z w,Uunif w*Z w)) P := by
  let A : Omega → Real × Real := fun w => (V w,W w)
  let B : Omega → Real × Real := fun w => ((1-Uunif w)*Z w,Uunif w*Z w)
  have hA : Measurable A := hV.prodMk hW
  have hB : Measurable B := by fun_prop
  letI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  letI : IsProbabilityMeasure (P.map B) := Measure.isProbabilityMeasure_map hB.aemeasurable
  have hind : ∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
      P {w | Uunif w ∈ A ∧ Z w ∈ B} = P {w | Uunif w ∈ A} * P {w | Z w ∈ B} := by
    intro a b ha hb
    exact hIndependent a ((fun p : Real × Real × Real => p.2.2) ⁻¹' b) ha
      (hb.preimage (measurable_snd.comp measurable_snd))
  change P.map A = P.map B
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro a b
  let f : Real × Real → Real := fun p => a p.1 * b p.2
  have hf : IsBoundedContinuousTest f := by
    refine ⟨(a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd),
      ‖a‖ * ‖b‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    intro p
    rw [show f p = a p.1 * b p.2 from rfl, abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm p.1)
      (by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm p.2)
      (abs_nonneg _) (norm_nonneg _)
  change (∫ p, f p ∂(P.map A)) = ∫ p, f p ∂(P.map B)
  rw [integral_map hA.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hB.aemeasurable hf.1.aestronglyMeasurable]
  rw [show (∫ w, f (B w) ∂P) = _ from
    uniformSplitIndependentIntegralV1 P Uunif Z hU hZ hUniform hind f hf]
  exact hTest f hf

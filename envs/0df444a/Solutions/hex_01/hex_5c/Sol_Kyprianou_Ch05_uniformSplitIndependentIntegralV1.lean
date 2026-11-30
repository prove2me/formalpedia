-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitIndependentIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:59:54.182684+00:00
-- url     : https://prove2.me/submissions/07b9933c-6fed-4849-a8bc-e76aa3660067

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Independent uniform and jump coordinates factor through a product law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U Z : Omega → Real) (hU : Measurable U) (hZ : Measurable Z)
    (hUniform : Measure.map U P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hInd : ∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
      P {w | U w ∈ A ∧ Z w ∈ B} = P {w | U w ∈ A} * P {w | Z w ∈ B})
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ w, f ((1-U w)*Z w,U w*Z w) ∂P) =
      ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P := by
  have hi : IndepFun U Z P := indepFun_iff_measure_inter_preimage_eq_mul.mpr hInd
  have hm := IndepFun.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable hi
  have hfC : Continuous f := hf.1
  let F := fun p : Real × Real => f ((1-p.1)*p.2,p.1*p.2)
  have hF : Continuous F := by fun_prop
  letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  obtain ⟨M,hM,hb⟩ := hf.2
  have hI : Integrable F ((P.map U).prod (P.map Z)) := by
    apply (integrable_const M).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa [F, Real.norm_eq_abs] using hb ((1-p.1)*p.2,p.1*p.2)
  have hG : StronglyMeasurable (fun z => ∫ r, F (r,z) ∂(P.map U)) :=
    hF.measurable.stronglyMeasurable.integral_prod_left
  calc
    _ = ∫ p, F p ∂(P.map (fun w => (U w,Z w))) :=
      (integral_map (hU.prodMk hZ).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((P.map U).prod (P.map Z)) := by rw [hm]
    _ = ∫ z, ∫ r, F (r,z) ∂(P.map U) ∂(P.map Z) :=
      integral_prod_symm F hI
    _ = ∫ w, ∫ r, F (r,Z w) ∂(P.map U) ∂P :=
      integral_map hZ.aemeasurable hG.aestronglyMeasurable
    _ = _ := by rw [hUniform]

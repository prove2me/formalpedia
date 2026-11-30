-- Prove2me | solution 1 for Kyprianou.Ch05.weightedStoppedProductLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:15.846111+00:00
-- url     : https://prove2.me/submissions/366167b2-5fc2-4063-bf62-21f9dbb53850

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Integrate a measurable stopped mark weight times a future-path kernel using the joint product law and Tonelli. -/
theorem solution
    {Omega A B : Type} [MeasurableSpace Omega] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Omega → A) (V : Omega → B) (nu : Measure B) [IsProbabilityMeasure nu]
    (hI : AEMeasurable I P) (hV : AEMeasurable V P)
    (hMap : P.map (fun w => (I w,V w)) = (P.map I).prod nu)
    (W : A → ENNReal) (K : A × B → ENNReal)
    (hW : Measurable W) (hK : Measurable K) :
    (∫⁻ w, W (I w)*K (I w,V w) ∂P) =
      ∫⁻ a, W a * (∫⁻ b, K (a,b) ∂nu) ∂(P.map I) := by
  letI : IsProbabilityMeasure (P.map I) := Measure.isProbabilityMeasure_map hI
  let f : A × B → ENNReal := fun z => W z.1*K z
  have hf : Measurable f := (hW.comp measurable_fst).mul hK
  calc
    _ = ∫⁻ z, f z ∂(P.map (fun w => (I w,V w))) :=
      (lintegral_map' hf.aemeasurable (hI.prodMk hV)).symm
    _ = ∫⁻ z, f z ∂((P.map I).prod nu) := by rw [hMap]
    _ = ∫⁻ a, ∫⁻ b, f (a,b) ∂nu ∂(P.map I) :=
      lintegral_prod f hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro a
      have hm : Measurable (fun b : B => K (a,b)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ b, W a * K (a,b) ∂nu) = _
      exact lintegral_const_mul (W a) hm

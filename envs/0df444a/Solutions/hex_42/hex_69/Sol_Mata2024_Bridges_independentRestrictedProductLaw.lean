-- Prove2me | solution 1 for Mata2024.Bridges.independentRestrictedProductLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:43:33.351885+00:00
-- url     : https://prove2.me/submissions/2b530d9a-92b3-4c6a-9a48-875d0d2a293a

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (Y : Ω → V)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (A : Set U) (hA : MeasurableSet A) (f : U → W) (hf : Measurable f) :
    (P.restrict (X ⁻¹' A)).map (fun ω => (f (X ω),Y ω)) =
      ((P.restrict (X ⁻¹' A)).map (f ∘ X)).prod (P.map Y) := by
  let R := P.restrict (X ⁻¹' A)
  letI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have H := hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hpre : (fun ω => (X ω,Y ω)) ⁻¹' (A ×ˢ (univ : Set V)) = X ⁻¹' A := by ext; simp
  have H₀ : R.map (fun ω => (X ω,Y ω)) = (R.map X).prod (P.map Y) := by
    unfold R
    rw [← hpre,← Measure.restrict_map (hX.prodMk hY) (hA.prod MeasurableSet.univ),
      H,← Measure.restrict_prod_eq_prod_univ,hpre,Measure.restrict_map hX hA]
  have hm := hf.prodMap (measurable_id (α:=V))
  change R.map (Prod.map f id ∘ fun ω => (X ω,Y ω)) = _
  rw [← Measure.map_map hm (hX.prodMk hY),H₀,
    ← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id,Measure.map_map hf hX]

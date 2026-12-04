-- Prove2me | solution 1 for realLevyProcessPullsBackAlongIndependentProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:52:42.493153+00:00
-- url     : https://prove2.me/submissions/32c57d5a-4150-4fbb-a0ee-5d40ade7caaa

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem probabilityProductFirstCylinderV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (S : Set Ω) : (P.prod mu) (Prod.fst ⁻¹' S) = P S := by
  have he : (Prod.fst : Ω × E → Ω) ⁻¹' S = S ×ˢ (univ : Set E) := by ext z; simp
  rw [he,Measure.prod_prod,measure_univ,mul_one]

private theorem probabilityProductFirstAEV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (p : Ω → Prop) :
    (∀ᵐ z ∂(P.prod mu), p z.1) ↔ ∀ᵐ w ∂P, p w := by
  rw [ae_iff,ae_iff]
  change (P.prod mu) (Prod.fst ⁻¹' {w | ¬p w}) = 0 ↔ P {w | ¬p w} = 0
  rw [probabilityProductFirstCylinderV1 P mu]

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (X : NNReal → Ω → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess (P.prod mu) (fun t z => X t z.1) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  refine ⟨fun t => (hm t).comp measurable_fst, ?_, ?_, ?_, ?_⟩
  · exact (probabilityProductFirstAEV1 P mu _).mpr h0
  · intro s t
    have hmap : Measure.map (Prod.fst : Ω × E → Ω) (P.prod mu) = P := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ Prod.fst) _ =
      Measure.map (X t ∘ Prod.fst) _
    rw [← Measure.map_map hDelta measurable_fst,← Measure.map_map (hm t) measurable_fst,hmap]
    exact hS s t
  · intro n times htimes A hA
    have he := hI n times htimes A hA
    simp_rw [← probabilityProductFirstCylinderV1 P mu] at he
    exact he
  · exact (probabilityProductFirstAEV1 P mu _).mpr hPath

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:25:03.74906+00:00
-- url     : https://prove2.me/submissions/ee74ddd5-9219-4c46-9f18-84571b30a423

import Mathlib
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_97.hex_95.Thm_Kyprianou_Ch03_rawNaturalDeterministicRestrictedPathV1
import Theorems.hex_aa.hex_d1.Thm_Kyprianou_Ch03_rawNaturalEventAETransferV1
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Transfer the raw-history deterministic Markov law to the Chapter 6 source process. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (s : NNReal) (A : Set Omega) (hA : MeasurableSet[PerfCorrMSQ.natFiltr X s] A) :
    Measure.map (fun w u => X (s+u) w-X s w) (P.restrict A) =
      P A • Measure.map (fun w u => X u w) P := by
  let Y : NNReal → Omega → Real := fun t w => if t=0 then 0 else X t w
  have hY : ProbabilityTheory.IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  have hm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t=0 <;> simp [Y,ht,hX.1 t]
  have heq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t=0 <;> simp [Y,ht,hw]
  obtain ⟨B,hB,hAB⟩ := Kyprianou.Ch03.rawNaturalEventAETransferV1 P X Y heq s A hA
  have h := Kyprianou.Ch03.rawNaturalDeterministicRestrictedPathV1 P Y hY hm s B hB
  have hShift : (fun w u => Y (s+u) w-Y s w) =ᵐ[P.restrict A] (fun w u => X (s+u) w-X s w) := by
    filter_upwards [ae_restrict_of_ae heq] with w hw
    funext u
    simp [hw]
  have hPath : (fun w u => Y u w) =ᵐ[P] (fun w u => X u w) := by
    filter_upwards [heq] with w hw
    funext u
    exact hw u
  rw [← Measure.restrict_congr_set hAB,← measure_congr hAB,Measure.map_congr hShift,Measure.map_congr hPath] at h
  exact h

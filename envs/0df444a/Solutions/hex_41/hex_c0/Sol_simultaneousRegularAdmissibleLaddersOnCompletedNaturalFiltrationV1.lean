-- Prove2me | solution 1 for simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:28:27.776941+00:00
-- url     : https://prove2.me/submissions/55278f28-f5f0-4cb5-9c7b-71a7dee7c810

import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Mathlib.Tactic
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0)) :
    ∃ (F : Filtration NNReal m) (L D : NNReal → Ω → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t=0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) D := by
  have hn := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨F,L,_,hF,hL,_⟩ := canonicalRegularInverseLadderBivariateExponentV1 P X hX hU
  obtain ⟨G,D,_,hG,hD',_⟩ := canonicalRegularInverseLadderBivariateExponentV1 P _ hn hD
  have neg_le (f : Ω → ℝ) :
      MeasurableSpace.comap (fun w => -f w) inferInstance ≤ MeasurableSpace.comap f inferInstance := by
    have h : @Measurable Ω ℝ (MeasurableSpace.comap f inferInstance) inferInstance f :=
      measurable_iff_comap_le.mpr le_rfl
    exact h.neg.comap_le
  have neg_eq (f : Ω → ℝ) :
      MeasurableSpace.comap (fun w => -f w) inferInstance = MeasurableSpace.comap f inferInstance :=
    le_antisymm (neg_le _) (by simpa only [neg_neg] using neg_le (fun w => -f w))
  have he (t : NNReal) : F t = G t := by
    rw [hF,hG]
    congr 1
    unfold PerfCorrMSQ.natFiltr
    apply iSup_congr
    intro u
    apply iSup_congr
    intro _
    by_cases hu : u = 0
    · simp [hu]
    · simpa only [hu, ↓reduceIte] using (neg_eq (X u)).symm
  exact ⟨F,L,D,hF,hL,by simpa only [he] using hD'⟩

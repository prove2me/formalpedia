-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.occupationClockIsContinuousMaximumLocalTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:59:27.9055+00:00
-- url     : https://prove2.me/submissions/7bdc8fb4-5a1d-42b6-a99d-fb14fe32d87b

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- In the negative-irregular case, ordinary occupation of the running
maximum is itself a continuous maximum local-time clock in the raw
filtration. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A := by
  obtain ⟨A, hAdapted, hPath, hOccupation, _hIntegral⟩ :=
    WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  have hA : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
      Continuous (fun t => A t w) := by
    intro w
    obtain ⟨h0, hm, hLip⟩ := hPath w
    exact ⟨h0, hm, hLip.continuous⟩
  have hSupport := WorkerC.occupationClockSupport
    P X hX hNegativeIrregular A hA hOccupation
  have hPathAE : ∀ᵐ w ∂P,
      Continuous (fun t => A t w) ∧
      Monotone (fun t => A t w) ∧
      A 0 w = 0 ∧ HasLocalTimeSupportAtMaximum X A w := by
    filter_upwards [hSupport.1] with w hs
    exact ⟨(hA w).2.2, (hA w).2.1, (hA w).1, hs⟩
  have hReg := WorkerC.occupationClockRawRegeneration
    P F X L A hX hL.2.2.2.2
    (fun w => ⟨(hA w).1, (hA w).2.1⟩) hOccupation
  have hNonzero : ∃ t : NNReal, 0 < P {w | A t w ≠ 0} := by
    refine ⟨1, ?_⟩
    have hPositive := hSupport.2
    have hMeasF : @Measurable Omega NNReal (F 1) inferInstance (A 1) :=
      hAdapted 1
    have hMeas : Measurable (A 1) :=
      hMeasF.mono (hL.1.2 1) le_rfl
    have hZeroSet : MeasurableSet {w | A 1 w = 0} :=
      hMeas (measurableSet_singleton (0 : NNReal))
    have hSet : MeasurableSet {w | A 1 w ≠ 0} := hZeroSet.compl
    have hAE : ∀ᵐ w ∂P, A 1 w ≠ 0 := by
      filter_upwards [hPositive] with w hw
      exact ne_of_gt (hw 1 (by norm_num))
    have hOne : P {w | A 1 w ≠ 0} = 1 :=
      (mem_ae_iff_prob_eq_one hSet).1 hAE
    simpa [hOne]
  refine ⟨A, ?_⟩
  exact ⟨hL.1, hAdapted, hPathAE, hNonzero, hReg⟩

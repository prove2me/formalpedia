-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderInverseOccupationSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:11:23.23892+00:00
-- url     : https://prove2.me/submissions/a8eed9f9-4329-4b7b-895f-c038b41b6c24

import Theorems.hex_b6.hex_3f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseOccupationSlope
import Theorems.hex_56.hex_d7.Thm_Kyprianou_Ch06_WorkerC_markedInverseOccupationSlope
import Theorems.hex_8a.hex_0e.Thm_Kyprianou_Ch06_WorkerC_closedEntranceZeroOneComplete
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))
    (hSurv : ∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) :
    ∀ᵐ omega ∂P, Tendsto (fun t : NNReal =>
      (inverseLocalTime L t omega).untopD 0 / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  letI : P.IsComplete := ⟨fun A hA => hL.1.2 0 A (hComplete 0 A hA)⟩
  rcases Kyprianou.Ch06.WorkerC.closedEntranceZeroOneComplete P X hX with hr | hi
  · exact Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlope P F X L a hX hL hComplete hAdapted hIndependentOfPast (hL.2.2.2.2.2.2.1 hr) hOccupation hSurv
  · exact Kyprianou.Ch06.WorkerC.markedInverseOccupationSlope P X L a (hL.2.2.2.2.2.2.2 hi) hOccupation

-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderTimeExponentWithOccupationDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:10:51.457283+00:00
-- url     : https://prove2.me/submissions/c1df4f53-b61f-4d7f-a7bf-76a7ad5d91fc

import Theorems.hex_6f.hex_ef.Thm_Kyprianou_Ch06_WorkerC_ladderTimeExponentExists
import Theorems.hex_9e.hex_50.Thm_Kyprianou_Ch06_WorkerC_ladderTimeInverseStrongSlope
import Theorems.hex_a9.hex_b3.Thm_Kyprianou_Ch06_WorkerC_identifyDriftFromInverseSlope
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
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
          (a : Real) * (L t omega : Real)) :
    let isTimeExponent := fun (kill d : NNReal) (nu : Measure NNReal) =>
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L s omega
          if tau = ⊤ then (0 : Real) else
            Real.exp (-(q : Real) * (↑(tau.untopD 0) : Real)) ∂P) =
          Real.exp (-(s : Real) * ((kill : Real) +
            (d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
    (∃ (kill : NNReal) (nu : Measure NNReal), isTimeExponent kill a nu) := by
  dsimp only
  obtain ⟨k, d, ν, hν, hInt, hExp⟩ :=
    Kyprianou.Ch06.WorkerC.ladderTimeExponentExists
      P F X L a hX hL hComplete hAdapted hIndependentOfPast hOccupation
  have hMeas (s : NNReal) : Measurable (fun w => inverseLocalTime L s w) := by
    apply measurable_of_Iic
    intro u
    cases u using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      exact hL.1.2 t _
        ((Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hL hComplete s).1 t)
  have hSlope := Kyprianou.Ch06.WorkerC.ladderTimeInverseStrongSlope
    P F X L a hX hL hComplete hAdapted hIndependentOfPast hOccupation
  have hd := Kyprianou.Ch06.WorkerC.identifyDriftFromInverseSlope
    P (fun s w => inverseLocalTime L s w) a k d ν hMeas hInt hExp hSlope
  subst d
  exact ⟨k, ν, hν, hInt, hExp⟩

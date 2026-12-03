-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularClockPriorSectionAERepresentableV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jonats Zerep
-- created : 2026-12-03T02:50:09.414414+00:00
-- url     : https://prove2.me/submissions/b73da9b6-fed6-478e-a894-ab75a5bdf2dd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_cc.hex_12.Thm_Kyprianou_Ch06_Bridges_regularClockPriorSectionFrozenRepresentativeV3
import Theorems.hex_64.hex_22.Thm_Kyprianou_Ch06_Bridges_excursionInverseClockIsStopTimeV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (s : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    ∀ t : NNReal, ∃ B : Set Omega, MeasurableSet[F t] B ∧
      P (({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ B ∪ (B \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}))) = 0 := by
  intro t
  obtain ⟨hfr, hagree⟩ :=
    Kyprianou.Ch06.Bridges.regularClockPriorSectionFrozenRepresentativeV3
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular s A hA t
  have hT : MeasurableSet[F t]
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)} :=
    Kyprianou.Ch06.Bridges.excursionInverseClockIsStopTimeV2
      P F X L hLocal hComplete s t
  exact ⟨{w | (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)},
    hfr.inter hT, hagree⟩

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markedClockPriorTailCondIndepV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T16:11:29.428384+00:00
-- url     : https://prove2.me/submissions/a045efe9-4e54-4468-afea-a376f22e599a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_a9.hex_7e.Thm_Kyprianou_Ch06_Bridges_markedClockTailRegenerationGivenStoppedInformationV3
import Theorems.hex_e9.hex_dd.Thm_Kyprianou_Ch06_Bridges_markedClockPriorAtInverseInformationV3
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
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
        term w, ((config w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal)
      (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A -> MeasurableSet B ->
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
        MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
        Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
          {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
        ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
          {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) ->
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} *
        P {w | (s : WithTop NNReal) < life w} =
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
        P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} := by
  dsimp only
  intro s A B hA hB hPartition
  let life := totalLocalTimeV2 L
  let term := terminalExcursionV2 X L
  let config := preterminalExcursionConfigurationV2 X L
  let prior (s : NNReal) (w : Omega) :=
    (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
  let tail (s : NNReal) (w : Omega) :
      WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
      term w, ((config w).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
  let hStop : IsStopTime F (fun w => excursionInverseClockV2 L s w) := by
    exact (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete
      P F X L hLocal hComplete s).1
  let H : Set Omega :=
    {w | (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A}
  have hH : MeasurableSet[InformationAtStop F
      (fun w => excursionInverseClockV2 L s w)] H := by
    simpa [H, prior, config] using
      Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3
        P X F L hX hLocal hComplete hAdapted hIndependentOfPast hMarked
        s hStop A hA hPartition
  have hJoint :
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (life w, term w, config w) ∈ B} := by
    simpa [life, term, config, tail] using
      Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3
        P X F L hX hLocal hComplete hAdapted hIndependentOfPast hMarked s H hH B hB
  have hMarg :
      P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w} *
          P {w | (life w, term w, config w) ∈ B} := by
    simpa [life, term, config, tail] using
      Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3
        P X F L hX hLocal hComplete hAdapted hIndependentOfPast hMarked s
        Set.univ MeasurableSet.univ B hB
  calc
    P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} *
        P {w | (s : WithTop NNReal) < life w} =
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail s w ∈ B} *
        P {w | (s : WithTop NNReal) < life w} := by
          congr 1
    _ = (P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (life w, term w, config w) ∈ B}) *
        P {w | (s : WithTop NNReal) < life w} := by rw [hJoint]
    _ = P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          (P {w | (s : WithTop NNReal) < life w} *
            P {w | (life w, term w, config w) ∈ B}) := by ac_rfl
    _ = P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} := by
            rw [← hMarg]
    _ = P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} := by
            congr 1

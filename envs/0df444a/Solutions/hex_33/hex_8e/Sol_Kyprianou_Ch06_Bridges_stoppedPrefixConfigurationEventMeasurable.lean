-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedPrefixConfigurationEventMeasurable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T00:23:06.577189+00:00
-- url     : https://prove2.me/submissions/bd013afa-c5b2-4ee9-9cf4-6cf0ad6e437b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Theorems.hex_08.hex_93.Thm_stoppedPrefixFrozenConfigurationEventMeasurable
import Theorems.hex_95.hex_60.Thm_stoppedPrefixFrozenConfigurationAgreementAE
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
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
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s : NNReal)
    (hStop : IsStopTime F (fun w => excursionInverseClockV2 L s w))
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A)
    (hPartition : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
        {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ))
    (t : NNReal) :
    MeasurableSet[F t]
      ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
       {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) := by
  let E : Set Omega :=
    {w | (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}
  let D : Set Omega :=
    {w | (preterminalExcursionConfigurationV2
      (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}
  let N : Set Omega := (E \ D) ∪ (D \ E)
  have hD : MeasurableSet[F t] D := by
    dsimp [D]
    exact (stoppedPrefixFrozenConfigurationEventMeasurable
      P X F L hX hLocal hComplete hAdapted hMarked s t A hA).inter (hStop t)
  have hNull : P N = 0 := by
    dsimp [E, D, N]
    exact stoppedPrefixFrozenConfigurationAgreementAE
      P X F L hX hLocal hMarked s t A hA
  have hDiff : MeasurableSet[F t] N := hComplete t N hNull
  have hSet : E = (D \ N) ∪ (N \ D) := by
    ext w
    simp [N, Set.mem_sdiff, Set.mem_union]
    tauto
  change MeasurableSet[F t] E
  rw [hSet]
  exact (hD.diff hDiff).union (hDiff.diff hD)

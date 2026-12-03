-- Prove2me | solution 1 for stoppedPrefixFrozenConfigurationEventMeasurable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Cloud 
-- created : 2026-12-03T02:00:49.066908+00:00
-- url     : https://prove2.me/submissions/5d4c199a-a734-4913-9278-219e8b439a55
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8d.hex_7c.Thm_Kyprianou_Ch06_stoppedPrefixFrozenConfigMeasurableFt
import Theorems.hex_49.hex_1f.Thm_Kyprianou_Ch06_restrictMarkedConfigMeasurable
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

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
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s t : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    MeasurableSet[F t]
      {w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by
  have h1 := Kyprianou.Ch06.stoppedPrefixFrozenConfigMeasurableFt
    P X F L hX hLocal hComplete hAdapted hMarked t
  have h2 := Kyprianou.Ch06.restrictMarkedConfigMeasurable (F t) _ h1 s
  exact h2 hA

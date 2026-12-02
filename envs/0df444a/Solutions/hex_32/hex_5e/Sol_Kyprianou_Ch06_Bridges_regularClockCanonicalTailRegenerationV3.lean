-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularClockCanonicalTailRegenerationV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T17:34:35.995157+00:00
-- url     : https://prove2.me/submissions/2376bb28-bceb-448b-a2c2-ecbf0672bd1c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_27.hex_24.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleConvergenceAlongContactStops
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Theorems.hex_86.hex_63.Thm_Kyprianou_Ch06_Bridges_regularStoppedTripleLawV3
import Theorems.hex_53.hex_63.Thm_Kyprianou_Ch06_Bridges_regularCanonicalTailFromTripleLawV3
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
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P, Tendsto (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w) atTop (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) (H : Set Omega)
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H)
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hB : MeasurableSet B) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual (w : Omega) := (life w, term w, config w)
    let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w,
        ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)) )
    P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} * P {w | actual w ∈ B} := by
  exact Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3
    P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular hMesh s H hH B hB
    (Kyprianou.Ch06.Bridges.regularStoppedTripleLawV3
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular hMesh s H hH)

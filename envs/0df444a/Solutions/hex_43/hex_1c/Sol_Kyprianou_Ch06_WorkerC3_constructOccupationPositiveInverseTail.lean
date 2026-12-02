-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.constructOccupationPositiveInverseTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:28:42.272679+00:00
-- url     : https://prove2.me/submissions/ec26ca46-9ef3-41d5-853f-c5350a71fefd

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_09.hex_56.Thm_Kyprianou_Ch06_WorkerC3_occupationClockIsContinuousMaximumLocalTime
import Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch06_WorkerC3_commonClockInversePositiveOccupationTail
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Construct the physical occupation clock and obtain positive contact
occupation immediately after every finite inverse level of the combined
clock. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0))
    (r : NNReal) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
      let C (t : NNReal) (w : Omega) := L t w + A t w
      ∃ T : Omega → WithTop NNReal,
        IsStopTime G T ∧
        (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
        (∀ᵐ w ∂P, ∀ a : NNReal,
          T w < (a : WithTop NNReal) →
          0 < (Measure.map Real.toNNReal
            (volume.restrict (Set.Ici (0 : Real))))
            (MaximumContactTimes X w ∩
              Set.Ioo ((T w).untopD 0) a)) := by
  obtain ⟨A, hA⟩ :=
    WorkerC3.occupationClockIsContinuousMaximumLocalTime
      P F X L hX hL hNegativeIrregular
  refine ⟨A, hA, ?_⟩
  exact WorkerC3.commonClockInversePositiveOccupationTail
    P F X L A hX hF hL hA hNegativeIrregular r

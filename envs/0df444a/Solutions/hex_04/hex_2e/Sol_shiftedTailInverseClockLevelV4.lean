-- Prove2me | solution 1 for shiftedTailInverseClockLevelV4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:42:04.915557+00:00
-- url     : https://prove2.me/submissions/7072af5a-34a2-44f3-a215-51eaf16f5616

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_6d.hex_b8.Thm_shiftedTailPrelevelV5
import Theorems.hex_8b.hex_e7.Thm_shiftedTailSurvivalContactV5
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (hContinuous : Continuous (fun t : NNReal => L t w))
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hZero : L 0 w = 0)
    (hFinite : excursionInverseClockV2 L s w ≠ ⊤) :
    (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
      L ((excursionInverseClockV2 L s w).untopD 0) w = s ∧
      (∀ t : NNReal, t < (excursionInverseClockV2 L s w).untopD 0 →
        L t w ≤ s) := by
  have hContact := shiftedTailSurvivalContactV5 L s w hContinuous hMonotone hZero hFinite
  have hBefore := shiftedTailPrelevelV5 L s w hMonotone hFinite
  exact ⟨hContact.1, hContact.2, hBefore⟩

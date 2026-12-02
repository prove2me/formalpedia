-- Prove2me | Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
-- name    : Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T18:31:23.907352+00:00
-- url     : https://prove2.me/theorems/45d0af6f-9ea8-5f54-9a30-a37b9ce330e8
-- title:
--   Kyprianou.Ch06.Bridges.canonicalStateFromTripleV3
-- statement:
--   Automatically extracted helper definition Kyprianou.Ch06.Bridges.canonicalStateFromTripleV3 from oversized parent candidate 62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2.
-- source:
--   candidate-decomposition:53637ae3-33ea-5f68-b245-d4e17f9b8749:62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2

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
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
namespace Kyprianou.Ch06.Bridges

noncomputable def canonicalStateFromTripleV3
    (g : NNReal → Real × Real × NNReal) :
    WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
  let Xg : NNReal → Unit → Real := fun t _ => (g t).1
  let Lg : NNReal → Unit → NNReal := fun t _ => (g t).2.2
  (totalLocalTimeV2 Lg (), terminalExcursionV2 Xg Lg (),
    preterminalExcursionConfigurationV2 Xg Lg ())
end Kyprianou.Ch06.Bridges



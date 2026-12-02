-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailLabelGtMeasurableSetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:04:50.37636+00:00
-- url     : https://prove2.me/submissions/772db06f-28f5-4d22-8ad2-7321f741f97a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution (s : NNReal) : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
  have h1 : MeasurableSet (Set.Ioi s : Set NNReal) := measurableSet_Ioi
  have hEq : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = (Set.Ioi s) ×ˢ (Set.univ : Set Kyprianou.Ch06.ExcursionMarkV2) := by
    ext a
    simp
  rw [hEq]
  exact h1.prod MeasurableSet.univ

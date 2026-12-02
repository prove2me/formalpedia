-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.infiniteLifetimeSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:10:52.891847+00:00
-- url     : https://prove2.me/submissions/fff6eed2-8a89-498e-9ca6-78221bbcd3ec

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution (h : Measurable Kyprianou.Ch06.excursionLifetimeV2) : MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = Top.top} := h (measurableSet_singleton Top.top)

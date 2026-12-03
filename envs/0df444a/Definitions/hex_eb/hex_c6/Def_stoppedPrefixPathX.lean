-- Prove2me | Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
-- name    : stoppedPrefixPathX
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-03T00:10:54.272834+00:00
-- url     : https://prove2.me/theorems/ebc623ee-3f5a-59a6-b2f8-0e73c26d9fa3
-- title:
--   stoppedPrefixPathX
-- statement:
--   Automatically extracted helper definition stoppedPrefixPathX from oversized parent candidate 71c4fc0adba1d696dc1c7d086da92cd8c742e7ab1c439db3e73334c4813a87b0.
-- source:
--   candidate-decomposition:338e28f9-9a03-5b8b-b150-07cc5c80b253:71c4fc0adba1d696dc1c7d086da92cd8c742e7ab1c439db3e73334c4813a87b0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

def stoppedPrefixPathX {Omega : Type} (X : NNReal → Omega → Real) (t : NNReal) :
    NNReal → Omega → Real := fun u w => X (min u t) w



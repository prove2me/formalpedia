-- Prove2me | Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
-- name    : stoppedPrefixPathL
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-03T00:10:55.853841+00:00
-- url     : https://prove2.me/theorems/75e7db42-f6d6-524d-af3d-2521bd57032f
-- title:
--   stoppedPrefixPathL
-- statement:
--   Automatically extracted helper definition stoppedPrefixPathL from oversized parent candidate 71c4fc0adba1d696dc1c7d086da92cd8c742e7ab1c439db3e73334c4813a87b0.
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

def stoppedPrefixPathL {Omega : Type} (L : NNReal → Omega → NNReal) (t : NNReal) :
    NNReal → Omega → NNReal := fun u w => L (min u t) w + (u - t)



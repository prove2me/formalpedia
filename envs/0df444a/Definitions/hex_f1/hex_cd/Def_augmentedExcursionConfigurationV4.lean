-- Prove2me | Definitions.hex_f1.hex_cd.Def_augmentedExcursionConfigurationV4
-- name    : augmentedExcursionConfigurationV4
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T17:57:08.337972+00:00
-- url     : https://prove2.me/theorems/f1cd6d12-98a9-5140-8f93-4692a3f666fc
-- title:
--   augmentedExcursionConfigurationV4
-- statement:
--   Automatically extracted helper definition augmentedExcursionConfigurationV4 from oversized parent candidate 8cc4ebe8fed45029d2621fc1524a29450ca4fc8fade07ed958c3c435e3c19064.
-- source:
--   candidate-decomposition:3e46aff2-fb51-5dc4-9ea6-247579b6ebc6:8cc4ebe8fed45029d2621fc1524a29450ca4fc8fade07ed958c3c435e3c19064

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

noncomputable def augmentedExcursionConfigurationV4
    {Omega : Type} (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (w : Omega) : Measure (NNReal × ExcursionMarkV2) :=
  if life w = ⊤ then config w else
    match term w with
    | none => config w
    | some m => config w + Measure.dirac ((life w).untopD 0, m)



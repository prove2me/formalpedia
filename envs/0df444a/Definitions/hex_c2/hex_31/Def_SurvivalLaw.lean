-- Prove2me | Definitions.hex_c2.hex_31.Def_SurvivalLaw
-- name    : SurvivalLaw
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T12:47:45.937862+00:00
-- url     : https://prove2.me/theorems/c2310c64-e3d5-5d3a-9775-5bec8cc2b3df
-- title:
--   SurvivalLaw
-- statement:
--   Automatically extracted helper definition SurvivalLaw from oversized parent candidate dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5.
-- source:
--   candidate-decomposition:bb6645a7-4533-5be4-beda-a7c29f43bffd:dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

def SurvivalLaw
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (q : Real) : Prop :=
  ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
    ENNReal.ofReal (Real.exp (-q*(s : Real)))



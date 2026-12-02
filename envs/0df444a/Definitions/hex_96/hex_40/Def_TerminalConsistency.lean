-- Prove2me | Definitions.hex_96.hex_40.Def_TerminalConsistency
-- name    : TerminalConsistency
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T12:47:48.229606+00:00
-- url     : https://prove2.me/theorems/9640dcb8-2fa6-5a5a-81fe-3ab2921f53d6
-- title:
--   TerminalConsistency
-- statement:
--   Automatically extracted helper definition TerminalConsistency from oversized parent candidate dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5.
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

def TerminalConsistency
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2) : Prop :=
  ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
    ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤



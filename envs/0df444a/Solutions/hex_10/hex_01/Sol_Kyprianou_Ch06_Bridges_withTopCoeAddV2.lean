-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:56:53.782301+00:00
-- url     : https://prove2.me/submissions/86c96199-b104-4735-aa17-4062c9a55356

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s t : NNReal) :
    ((s + t : NNReal) : WithTop NNReal) = (s : WithTop NNReal) + (t : WithTop NNReal) := by
  exact WithTop.coe_add s t

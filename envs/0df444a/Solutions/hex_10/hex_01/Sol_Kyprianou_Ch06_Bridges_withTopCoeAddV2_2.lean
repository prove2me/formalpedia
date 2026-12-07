-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:18.050488+00:00
-- url     : https://prove2.me/submissions/fee3492e-0976-482c-83d9-b70d92cebfa8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (s t : NNReal) :
    ((s + t : NNReal) : WithTop NNReal) = (s : WithTop NNReal) + (t : WithTop NNReal) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

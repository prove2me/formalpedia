-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:08:28.753156+00:00
-- url     : https://prove2.me/submissions/58285c6e-8d2e-4817-bc50-7d60d53ba88c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s a : NNReal) (h : s ≤ a) :
    (a - s) + s = a := by
  have h1 : s + (a - s) = a :=
    Kyprianou.Ch06.Bridges.shiftAddSubCancelV2 s a h
  rwa [add_comm] at h1

-- Prove2me | solution 2 for FD1D.V5.spatialCoordinate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:26.575469+00:00
-- url     : https://prove2.me/submissions/725e7594-bb9f-42f0-8f89-a5ed1c8abad7

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
theorem solution (j : Fin m) :
    Measurable (fun s : SpatialState m => (s j : ℝ)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

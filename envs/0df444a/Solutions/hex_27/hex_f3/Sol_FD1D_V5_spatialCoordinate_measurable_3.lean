-- Prove2me | solution 3 for FD1D.V5.spatialCoordinate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:26:55.637283+00:00
-- url     : https://prove2.me/submissions/8c802675-fdec-4ae5-9027-8c9d0ad1c97b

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop

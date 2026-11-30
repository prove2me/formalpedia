-- Prove2me | solution 1 for FD1D.V5.spatialCoordinate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:36:51.26638+00:00
-- url     : https://prove2.me/submissions/09073822-755f-4d2c-9ffb-d8b9ee00f0d4

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Theorems.hex_cf.hex_70.Thm_FD1D_V5_spatialState_eval_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (j : Fin m) :
    Measurable (fun s : SpatialState m => (s j : ℝ)) :=
  measurable_subtype_coe.comp (spatialState_eval_measurable j)
end FD1D.V5

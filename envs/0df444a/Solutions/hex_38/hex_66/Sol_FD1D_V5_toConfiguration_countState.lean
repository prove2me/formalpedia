-- Prove2me | solution 1 for FD1D.V5.toConfiguration_countState
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:31:15.073595+00:00
-- url     : https://prove2.me/submissions/c81abdb2-7ebf-43f8-a07f-81e67ae553a8

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (L : ℕ) (s : SpatialState m) :
    (toConfiguration L s).countState = spatialCount L s :=
  rfl
end FD1D.V5

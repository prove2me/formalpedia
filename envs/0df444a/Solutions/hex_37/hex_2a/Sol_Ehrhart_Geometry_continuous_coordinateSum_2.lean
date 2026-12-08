-- Prove2me | solution 2 for Ehrhart.Geometry.continuous_coordinateSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:47:11.745854+00:00
-- url     : https://prove2.me/submissions/39009b75-9613-4e86-931e-3f8837ef72e1

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.Geometry
open Set MeasureTheory
open scoped BigOperators
theorem solution (n : ℕ) :
    Continuous (coordinateSum n) := by 
  first | continuity | measurability | simp

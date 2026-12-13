-- Prove2me | solution 2 for Ehrhart.Geometry.continuous_simplexDilation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:47.181743+00:00
-- url     : https://prove2.me/submissions/90f51a4a-4190-41c9-9dff-29de122c8139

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
    Continuous (simplexDilation n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold simplexDilation; first | fun_prop | continuity | measurability | simp_all | aesop)

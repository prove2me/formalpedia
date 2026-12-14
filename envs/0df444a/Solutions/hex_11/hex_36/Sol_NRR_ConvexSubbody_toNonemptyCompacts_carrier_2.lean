-- Prove2me | solution 2 for NRR.ConvexSubbody.toNonemptyCompacts_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:01.768833+00:00
-- url     : https://prove2.me/submissions/59ece091-e66e-4048-a917-e31a7f3824e1

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C : ConvexSubbody K) :
    (C.toNonemptyCompacts : Set Plane) = (C.body : Set Plane) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Plane; first | rfl | ring | abel | norm_num | simp_all | grind)

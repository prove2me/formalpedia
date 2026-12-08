-- Prove2me | solution 3 for NRR.ConvexSubbody.supportFunction_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:58.777488+00:00
-- url     : https://prove2.me/submissions/245eff1b-3d9a-45b0-a93e-61c30f539e26

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C : ConvexSubbody K) (u : Plane) :
    C.supportFunction u = sSup ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) := by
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

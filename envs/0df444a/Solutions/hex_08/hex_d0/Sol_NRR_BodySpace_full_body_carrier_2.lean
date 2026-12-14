-- Prove2me | solution 2 for NRR.BodySpace.full_body_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:45.501802+00:00
-- url     : https://prove2.me/submissions/e22f2a7b-33c2-42f1-9b4c-87038a3223e6

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
theorem solution (K : Geometry.ConvexBody Plane) :
    ((full K).body : Set Plane) = (K : Set Plane) := by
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

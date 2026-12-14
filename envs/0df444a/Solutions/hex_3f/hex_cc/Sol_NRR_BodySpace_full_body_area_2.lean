-- Prove2me | solution 2 for NRR.BodySpace.full_body_area
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:37.926385+00:00
-- url     : https://prove2.me/submissions/b4d9123e-1724-41a2-9cd3-db37d71ce9bb

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
theorem solution (K : Geometry.ConvexBody Plane) :
    (full K).body.area = K.area := by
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
  | (try unfold full; try unfold body.area; try unfold K.area; first | rfl | ring | abel | norm_num | simp_all | grind)

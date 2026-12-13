-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.coordinateReflection_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.519654+00:00
-- url     : https://prove2.me/submissions/5ae4a667-96c7-47b0-8532-8f26f1798299

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem solution (i j : Fin 4) (x : V) :
    coordinateReflection i x j = if j = i then -x j else x j := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coordinateReflection; first | rfl | simp_all | ring | omega | grind | aesop)

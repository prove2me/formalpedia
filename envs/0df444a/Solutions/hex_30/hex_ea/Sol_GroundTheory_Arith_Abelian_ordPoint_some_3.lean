-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.ordPoint_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:42:18.576373+00:00
-- url     : https://prove2.me/submissions/ad91cf4c-2d78-4345-9f6d-737fa59557ce

import Mathlib
import Definitions.hex_c2.hex_94.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsNorm
import Definitions.hex_b5.hex_82.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
variable [IsAlgClosed F] [W.IsElliptic]
theorem solution {x y : F} (h : W.toAffine.Nonsingular x y) :
    ordPoint W (.some x y h) = ordAtIdeal W (heightOneOfNonsingular h) := by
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
  | (try unfold ordPoint; try unfold some; try unfold ordAtIdeal; first | rfl | ring | abel | norm_num | simp_all | grind)

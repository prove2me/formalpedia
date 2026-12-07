-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.algebraMap_C_functionField
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:44:23.266557+00:00
-- url     : https://prove2.me/submissions/74bcf1fd-0a9a-4ce2-98c0-c1867035fc96

import Mathlib
import Definitions.hex_b5.hex_82.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsOrd
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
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
theorem solution (c : F) :
    algebraMap F[X] W.toAffine.FunctionField (C c) = algebraMap F W.toAffine.FunctionField c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

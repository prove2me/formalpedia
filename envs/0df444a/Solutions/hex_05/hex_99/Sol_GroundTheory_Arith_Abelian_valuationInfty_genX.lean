-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_genX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:28:09.068044+00:00
-- url     : https://prove2.me/submissions/ffd1e492-8203-4bf1-83cb-b6c886a99cca

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_23.hex_eb.Thm_GroundTheory_Arith_Abelian_ordInfty_X
import Theorems.hex_6e.hex_f3.Thm_GroundTheory_Arith_Abelian_valuationInfty_eq_exp
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : valuationInfty W (genX W) = exp 2 := by
  have h := ordInfty_X W
  have h0 : genX W ≠ 0 := by
    intro h0
    change ordInfty W (genX W) = -2 at h
    rw [h0] at h
    simp [ordInfty] at h
  rw [valuationInfty_eq_exp W h0]
  change exp (-ordInfty W (genX W)) = _
  rw [show ordInfty W (genX W) = -2 from h]
  rfl
end GroundTheory.Arith.Abelian

-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_genY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:46.606204+00:00
-- url     : https://prove2.me/submissions/ff925297-6e6c-4874-8f3b-aab2a7346224

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_5c.hex_ed.Thm_GroundTheory_Arith_Abelian_genY_ne_zero
import Theorems.hex_f0.hex_9b.Thm_GroundTheory_Arith_Abelian_ordInfty_Y
import Theorems.hex_6e.hex_f3.Thm_GroundTheory_Arith_Abelian_valuationInfty_eq_exp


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
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : valuationInfty W (genY W) = exp 3 := by
  have h := ordInfty_Y W
  rw [valuationInfty_eq_exp W (genY_ne_zero W)]
  change exp (-ordInfty W (genY W)) = _
  rw [show ordInfty W (genY W) = -3 from h]
  rfl
end GroundTheory.Arith.Abelian

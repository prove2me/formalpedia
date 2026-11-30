-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_translate_genX_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:36.331167+00:00
-- url     : https://prove2.me/submissions/e9e9fee8-7097-4dd6-a220-48c845e708fc

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_04.hex_9f.Thm_GroundTheory_Arith_Abelian_valuationInfty_genY
import Theorems.hex_53.hex_de.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_le
import Theorems.hex_e3.hex_7f.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_mul_le
import Theorems.hex_68.hex_ae.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX_sub_const
import Theorems.hex_49.hex_91.Thm_GroundTheory_Arith_Abelian_genX_sub_const_ne_zero
import Theorems.hex_6f.hex_52.Thm_GroundTheory_Arith_Abelian_translate_coords
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_Arith_Abelian_genY_sq_add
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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {xR yR : F} (hR : W.toAffine.Nonsingular xR yR) :
    valuationInfty W (translate W (.some xR yR hR) (genX W) - ι xR) < 1 := by
  obtain ⟨hu, -⟩ := translate_coords W hR
  set u := translate W (.some xR yR hR) (genX W)
  set D := genX W - ι xR with hDdef
  have hD : D ≠ 0 := genX_sub_const_ne_zero W xR
  set ℓ := (genY W - ι yR) / D
  have hℓ : ℓ * D = genY W - ι yR := div_mul_cancel₀ _ hD
  have hid : D ^ 2 * (u - ι xR) = ι (-(W.a₁ * xR + W.a₃ + 2 * yR)) * genY W +
      ι (3 * xR ^ 2 + 2 * W.a₂ * xR + W.a₄ - W.a₁ * yR) * genX W +
      ι (W.a₁ * xR * yR - W.a₂ * xR ^ 2 + W.a₆ - 2 * xR ^ 3 + yR ^ 2) := by
    rw [hu]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (ℓ * D + (genY W - ι yR)) * hℓ + ι W.a₁ * D * hℓ + genY_sq_add W
  have hN : valuationInfty W (ι (-(W.a₁ * xR + W.a₃ + 2 * yR)) * genY W +
      ι (3 * xR ^ 2 + 2 * W.a₂ * xR + W.a₄ - W.a₁ * yR) * genX W +
      ι (W.a₁ * xR * yR - W.a₂ * xR ^ 2 + W.a₆ - 2 * xR ^ 3 + yR ^ 2)) ≤ exp 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · exact valuationInfty_const_mul_le W _ (valuationInfty_genY W).le
    · exact valuationInfty_const_mul_le W _ (by rw [valuationInfty_genX, exp_le_exp]; norm_num)
    · exact (valuationInfty_const_le W _).trans (by rw [← exp_zero, exp_le_exp]; norm_num)
  have hv := congrArg (valuationInfty W) hid
  rw [Valuation.map_mul, Valuation.map_pow, valuationInfty_genX_sub_const] at hv
  rw [← hv] at hN
  by_contra hge
  rw [not_lt] at hge
  have : exp 2 ^ 2 ≤ exp 2 ^ 2 * valuationInfty W (u - ι xR) := le_mul_of_one_le_right' hge
  have h4 : (exp 2 : ℤᵐ⁰) ^ 2 = exp 4 := by rw [← exp_nsmul]; norm_num
  rw [h4] at this
  have := this.trans hN
  rw [exp_le_exp] at this
  norm_num at this
end GroundTheory.Arith.Abelian

-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.ordPoint_mulPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:17.567216+00:00
-- url     : https://prove2.me/submissions/e38c9e95-0ab4-4a38-92ef-f02029a1212f

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_2e.hex_05.Thm_GroundTheory_Arith_Abelian_valuationPoint_mulPullback
import Theorems.hex_85.hex_22.Thm_GroundTheory_Arith_Abelian_valuationPoint_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0) (P : W.toAffine.Point)
    {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ordPoint W P (mulPullback W n hn0 f) = ordPoint W (n • P) f := by
  have hf' : mulPullback W n hn0 f ≠ 0 := (map_ne_zero_iff _ (mulPullback W n hn0).injective).mpr hf
  have h := valuationPoint_mulPullback W hn hn0 P f
  rw [valuationPoint_eq_exp W P hf', valuationPoint_eq_exp W (n • P) hf, exp_inj] at h
  exact neg_injective h
end GroundTheory.Arith.Abelian

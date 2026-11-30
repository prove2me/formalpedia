-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.divisorOf_mulPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:07.444398+00:00
-- url     : https://prove2.me/submissions/a098e655-98f0-49ed-9c7f-cf14834d3095

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_02.hex_fe.Thm_GroundTheory_Arith_Abelian_ordPoint_mulPullback
import Theorems.hex_87.hex_e5.Thm_GroundTheory_Arith_Abelian_mulPullbackDivisor_apply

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
theorem _root_.solution {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    divisorOf W (mulPullback W n hn0 f) = mulPullbackDivisor W hn (divisorOf W f) := by
  ext P
  rw [divisorOf_apply, mulPullbackDivisor_apply, divisorOf_apply, ordPoint_mulPullback W hn hn0 P hf]
end GroundTheory.Arith.Abelian

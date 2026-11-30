-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationPoint_mulPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:43.656031+00:00
-- url     : https://prove2.me/submissions/a28ede01-2560-4a26-b1d9-3969fe53b608

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_35.hex_54.Thm_GroundTheory_Arith_Abelian_translate_comp_mulPullback
import Theorems.hex_ad.hex_36.Thm_GroundTheory_Arith_Abelian_valuationInfty_mulPullback
import Theorems.hex_9a.hex_a9.Thm_GroundTheory_Arith_Abelian_valuationInfty_translate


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
    (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    valuationPoint W P (mulPullback W n hn0 f) = valuationPoint W (n • P) f := by
  rw [← valuationInfty_translate, ← valuationInfty_translate,
    ← valuationInfty_mulPullback W hn hn0 (translate W (n • P) f)]
  exact congrArg (valuationInfty W) (DFunLike.congr_fun (translate_comp_mulPullback W hn0 P) f)
end GroundTheory.Arith.Abelian

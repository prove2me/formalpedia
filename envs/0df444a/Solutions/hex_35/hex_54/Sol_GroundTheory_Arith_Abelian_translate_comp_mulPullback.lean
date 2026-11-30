-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_comp_mulPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:37:46.881785+00:00
-- url     : https://prove2.me/submissions/28b21d5b-22f1-4ce5-b133-3fae67d608ea

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_70.hex_0b.Thm_GroundTheory_Arith_Abelian_map_mulPullback_genericPoint
import Theorems.hex_f0.hex_85.Thm_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint
import Theorems.hex_7c.hex_a5.Thm_GroundTheory_Arith_Abelian_map_constPoint
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint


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
theorem _root_.solution {n : ℤ} (hn : n ≠ 0) (P : W.toAffine.Point) :
    (translate W P).comp (mulPullback W n hn) = (mulPullback W n hn).comp (translate W (n • P)) := by
  apply algHom_eq_of_map_genericPoint
  rw [← Point.map_map, ← Point.map_map, map_mulPullback_genericPoint, map_zsmul,
    map_translate_genericPoint, map_translate_genericPoint, map_add, map_mulPullback_genericPoint,
    map_constPoint, zsmul_add, map_zsmul]
end GroundTheory.Arith.Abelian

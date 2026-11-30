-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:37:54.647391+00:00
-- url     : https://prove2.me/submissions/6e2447bb-d85b-421a-9a05-63634f2a5489

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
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
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (R S : W.toAffine.Point) :
    translate W (R + S) = (translate W R).comp (translate W S) := by
  apply algHom_eq_of_map_genericPoint
  rw [map_translate_genericPoint, ← Point.map_map, map_translate_genericPoint,
    map_add (Point.map (translate W R)), map_translate_genericPoint, map_constPoint,
    map_add (constPoint W), add_assoc]
end GroundTheory.Arith.Abelian

-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.aeval_genX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:44:20.786365+00:00
-- url     : https://prove2.me/submissions/02944037-50f2-4054-85d7-4622e1398e6e

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
omit [DecidableEq F] [W.IsElliptic] [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (p : F[X]) :
    aeval (genX W) p = algebraMap F[X] W.toAffine.FunctionField p := by
  simp only [genX_eq, aeval_algebraMap_apply, aeval_X_left, AlgHom.id_apply]
end GroundTheory.Arith.Abelian

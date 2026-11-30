-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.negFF_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:16.312198+00:00
-- url     : https://prove2.me/submissions/617d1565-4102-4536-bf71-4dcf2f3c7826

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Theorems.hex_bc.hex_74.Thm_GroundTheory_Global_xOf_neg
import Theorems.hex_dc.hex_a1.Thm_GroundTheory_Global_xOf_map
import Theorems.hex_ee.hex_07.Thm_GroundTheory_Arith_Abelian_Isogeny_app_genericPoint
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : negFF E φ.x = φ.x := by
  have hG : IsGenPt E (genericPoint E) := transcendental_genX E
  have e := map_genEval_neg φ.respectsAdd hG
  have e2 : Point.map (genEval E (genericPoint E) hG) φ.1 = φ.1 := φ.app_genericPoint hG
  rw [e2] at e
  have := congrArg (xOf _) e
  rw [xOf_neg, xOf_map] at this
  exact this
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global

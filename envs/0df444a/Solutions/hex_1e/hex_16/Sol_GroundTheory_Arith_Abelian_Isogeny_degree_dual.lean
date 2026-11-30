-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.degree_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:20:42.455947+00:00
-- url     : https://prove2.me/submissions/1116e818-4c55-4894-a648-0860c0b4a57c

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_b6.hex_64.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_comp
import Theorems.hex_76.hex_c4.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_comp
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
variable (φ : Isogeny E E')
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution : φ.dual.degree = φ.degree := by
  have h := congrArg Isogeny.degree φ.dual_comp
  rw [degree_comp, degree_mulIsogeny, Int.natAbs_natCast, sq] at h
  exact Nat.eq_of_mul_eq_mul_right φ.degree_pos h
end GroundTheory.Arith.Abelian.Isogeny

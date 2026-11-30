-- Prove2me | Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:58:22.420178+00:00
-- url     : https://prove2.me/theorems/95599b88-7075-52e1-bd33-af22f39ab34b
-- title:
--   Divisors Pullback
-- statement:
--   Definitions and structural lemmas for Divisors Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Theorems.hex_75.hex_0f.Thm_GroundTheory_Arith_Abelian_card_zsmul_eq_zero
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
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable def mulPullback (n : ℤ) (hn : n ≠ 0) :
    W.toAffine.FunctionField →ₐ[F] W.toAffine.FunctionField :=
  (mulIsogeny W n hn).comap
variable [IsAlgClosed F]
theorem finite_setOf_zsmul_eq {n : ℤ} (hn : (n : F) ≠ 0) (Q : W.toAffine.Point) :
    {P : W.toAffine.Point | n • P = Q}.Finite := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcard := card_zsmul_eq_zero W hn
  have hker : {P : W.toAffine.Point | n • P = 0}.Finite := by
    rw [← Set.finite_coe_iff]
    refine Nat.finite_of_card_ne_zero ?_
    change Nat.card {P : W.toAffine.Point // n • P = 0} ≠ 0
    rw [hcard]
    positivity
  rcases Set.eq_empty_or_nonempty {P : W.toAffine.Point | n • P = Q} with h | ⟨P₀, hP₀⟩
  · rw [h]; exact Set.finite_empty
  · refine (hker.image (· + P₀)).subset fun P hP => ⟨P - P₀, ?_, sub_add_cancel P P₀⟩
    change n • (P - P₀) = 0
    rw [zsmul_sub, hP, hP₀.out, sub_self]
noncomputable def mulPullbackDivisor {n : ℤ} (hn : (n : F) ≠ 0) :
    CurveDivisor W →+ CurveDivisor W where
  toFun D := Finsupp.ofSupportFinite (fun P => D (n • P)) (by
    refine (D.support.finite_toSet.biUnion fun Q _ => finite_setOf_zsmul_eq W hn Q).subset ?_
    intro P hP
    exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hP) rfl)
  map_zero' := by ext P; rfl
  map_add' D D' := by ext P; rfl
end GroundTheory.Arith.Abelian



-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_zsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:08:31.319324+00:00
-- url     : https://prove2.me/submissions/5ff5a068-4022-4eca-9905-5211ea9c03c1

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_27.hex_d3.Thm_GroundTheory_Arith_Abelian_exists_eq_some_xOf
import Theorems.hex_40.hex_8a.Thm_GroundTheory_Arith_Abelian_xOf_zsmul
import Theorems.hex_0c.hex_16.Thm_GroundTheory_Arith_Abelian_zsmul_eq_zero_iff
import Theorems.hex_6c.hex_fe.Thm_P2M_GroundTheory_Arith_Abelian_isCoprime____Sq_a9e3a7b07819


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
theorem _root_.solution {n : ℤ} (hn : n ≠ 0) (Q : W.toAffine.Point) : ∃ P, n • P = Q := by
  classical
  cases Q with
  | zero => exact ⟨0, smul_zero n⟩
  | some xQ yQ hQ =>
    set p : F[X] := W.Φ n - C xQ * W.ΨSq n with hpdef
    have hlt : (C xQ * W.ΨSq n).natDegree < (W.Φ n).natDegree := by
      rw [natDegree_Φ]
      calc (C xQ * W.ΨSq n).natDegree ≤ (W.ΨSq n).natDegree := natDegree_C_mul_le _ _
        _ ≤ n.natAbs ^ 2 - 1 := natDegree_ΨSq_le W n
        _ < n.natAbs ^ 2 := by
          have : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn) 2
          omega
    have hdeg : p.natDegree = n.natAbs ^ 2 := by
      rw [hpdef, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_Φ]
    have hpos : 0 < p.natDegree := by rw [hdeg]; exact pow_pos (Int.natAbs_pos.mpr hn) 2
    have hdeg0 : p.degree ≠ 0 := (natDegree_pos_iff_degree_pos.mp hpos).ne'
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hdeg0
    have hx₀' : (W.Φ n).eval x₀ = xQ * (W.ΨSq n).eval x₀ := by
      rw [IsRoot, hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hx₀
      exact hx₀
    have hψ : (W.ΨSq n).eval x₀ ≠ 0 := by
      intro h0
      obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W n
      have := congrArg (eval x₀) hab
      rw [eval_add, eval_mul, eval_mul, h0, hx₀', h0, mul_zero, mul_zero, mul_zero, add_zero,
        eval_one] at this
      exact zero_ne_one this
    obtain ⟨y₀, hy₀⟩ := exists_equation W x₀
    have h₀ : W.toAffine.Nonsingular x₀ y₀ := equation_iff_nonsingular.mp hy₀
    have hne : n • Point.some x₀ y₀ h₀ ≠ 0 := fun h => hψ ((zsmul_eq_zero_iff W h₀ n).mp h)
    have hx : xOf W (n • Point.some x₀ y₀ h₀) = xQ := by
      rw [xOf_zsmul W h₀ n hψ, hx₀', mul_div_cancel_right₀ _ hψ]
    have key : ∀ {x y : F} (h : W.toAffine.Nonsingular x y), x = xQ →
        Point.some x y h = Point.some xQ yQ hQ ∨ Point.some x y h = -Point.some xQ yQ hQ := by
      rintro x y h rfl
      rcases Y_eq_of_X_eq h.1 hQ.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [Point.neg_some]
        subst hy
        rfl
    obtain ⟨y', h', he⟩ := exists_eq_some_xOf W hne
    rcases key h' hx with e | e
    · exact ⟨_, he.trans e⟩
    · refine ⟨-Point.some x₀ y₀ h₀, ?_⟩
      rw [smul_neg, he, e, neg_neg]
end GroundTheory.Arith.Abelian

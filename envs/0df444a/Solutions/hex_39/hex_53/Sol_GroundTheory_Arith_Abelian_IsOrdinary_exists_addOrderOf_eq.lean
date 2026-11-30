-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsOrdinary.exists_addOrderOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:06:35.155214+00:00
-- url     : https://prove2.me/submissions/1ce6b286-7fad-46e8-a678-ffa9f4bc4ffc

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_1f.hex_15.Thm_GroundTheory_Arith_Abelian_exists_zsmul_eq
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
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]
namespace GroundTheory.Arith.Abelian
namespace IsOrdinary
theorem _root_.solution (h : IsOrdinary E p) (r : ℕ) :
    ∃ Q : E.toAffine.Point, p ^ r • Q = 0 ∧ addOrderOf Q = p ^ r := by
  cases r with
  | zero => exact ⟨0, smul_zero _, by rw [addOrderOf_zero, pow_zero]⟩
  | succ s =>
    have h' : ¬ IsSupersingular E p := h
    simp only [IsSupersingular, not_forall] at h'
    obtain ⟨P, hP, hP0⟩ := h'
    have hn : ((p ^ s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero s hp.out.ne_zero
    obtain ⟨Q, hQ⟩ := exists_zsmul_eq E hn P
    rw [natCast_zsmul] at hQ
    have hfin : p ^ (s + 1) • Q = 0 := by rw [pow_succ', ← smul_smul, hQ, hP]
    exact ⟨Q, hfin, addOrderOf_eq_prime_pow (by rw [hQ]; exact hP0) hfin⟩
end IsOrdinary
end GroundTheory.Arith.Abelian

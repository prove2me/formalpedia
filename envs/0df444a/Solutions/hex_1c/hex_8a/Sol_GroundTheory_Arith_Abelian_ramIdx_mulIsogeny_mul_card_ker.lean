-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.ramIdx_mulIsogeny_mul_card_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:51.523215+00:00
-- url     : https://prove2.me/submissions/405c9976-1153-4059-98fa-6cb2dea1ebac

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_fc.hex_ea.Thm_GroundTheory_Arith_Abelian_ordPoint_zero_poly
import Theorems.hex_0b.hex_d5.Thm_GroundTheory_Arith_Abelian_ordPoint_some_poly_of_eval_ne
import Theorems.hex_63.hex_ab.Thm_GroundTheory_Arith_Abelian_algebraMap_poly_ne_zero
import Theorems.hex_42.hex_b5.Thm_GroundTheory_Arith_Abelian_ordPoint_div
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_75.hex_02.Thm_GroundTheory_Arith_Abelian_Isogeny_ordPoint_comap
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
import Theorems.hex_0b.hex_16.Thm_GroundTheory_Arith_Abelian_aeval_genX
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
import Theorems.hex_db.hex_f1.Thm_GroundTheory_Arith_Abelian_mulIsogeny_alt
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_0c.hex_16.Thm_GroundTheory_Arith_Abelian_zsmul_eq_zero_iff
import Theorems.hex_0a.hex_d0.Thm_P2M_GroundTheory_Arith_Abelian__Sq_ne_zero_of_ne_zero_fd3fba5d47fb
import Theorems.hex_6c.hex_fe.Thm_P2M_GroundTheory_Arith_Abelian_isCoprime____Sq_a9e3a7b07819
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) :
    (mulIsogeny E n hn).ramIdx * Nat.card (mulIsogeny E n hn).pointHom.ker = n.natAbs ^ 2 := by
  classical
  set φ := mulIsogeny E n hn
  set e := φ.ramIdx
  have hΨ0 : E.ΨSq n ≠ 0 := ΨSq_ne_zero_of_ne_zero E hn
  have hΦ0 : E.Φ n ≠ 0 := by
    intro h
    have := E.natDegree_Φ n
    rw [h, natDegree_zero] at this
    have : 0 < n.natAbs ^ 2 := by have := Int.natAbs_pos.mpr hn; positivity
    omega
  set a := algebraMap F[X] E.toAffine.FunctionField (E.ΨSq n)
  set b := algebraMap F[X] E.toAffine.FunctionField (E.Φ n)
  have ha : a ≠ 0 := algebraMap_poly_ne_zero E hΨ0
  have hb : b ≠ 0 := algebraMap_poly_ne_zero E hΦ0
  have hx : φ.comap (genX E) = b / a := by
    rw [Isogeny.comap_genX, mulIsogeny_alt, aeval_genX, aeval_genX]
  have hgx : genX E ≠ 0 := genX_ne_zero' E
  have hordx : ordPoint E 0 (genX E) = -2 := by
    have := ordPoint_zero_poly E (p := X) X_ne_zero
    rw [natDegree_X] at this
    rw [genX_eq]; simpa using this
  have hker : ∀ T : E.toAffine.Point, T ∈ φ.pointHom.ker ↔ n • T = 0 := fun T => by
    rw [AddMonoidHom.mem_ker, Isogeny.pointHom_apply, Isogeny.pointMap_mulIsogeny]

  have hO : (e : ℤ) = (n.natAbs ^ 2 : ℕ) - ((E.ΨSq n).natDegree : ℤ) := by
    have h1 := φ.ordPoint_comap 0 hgx
    rw [Isogeny.pointMap_mulIsogeny, smul_zero, hordx, hx, ordPoint_div E 0 hb ha,
      ordPoint_zero_poly E hΦ0, ordPoint_zero_poly E hΨ0, E.natDegree_Φ n] at h1
    linarith

  have hA : ∀ {x₀ y₀ : F} (h : E.toAffine.Nonsingular x₀ y₀),
      ordPoint E (.some x₀ y₀ h) a = if n • (Point.some x₀ y₀ h) = 0 then 2 * (e : ℤ) else 0 := by
    intro x₀ y₀ h
    split_ifs with hT
    · have hz : (E.ΨSq n).eval x₀ = 0 := (zsmul_eq_zero_iff E h n).mp hT
      have hΦe : (E.Φ n).eval x₀ ≠ 0 := by
        intro hΦ
        obtain ⟨u, v, huv⟩ := isCoprime_Φ_ΨSq E n
        have := congrArg (eval x₀) huv
        simp only [eval_add, eval_mul, hΦ, hz, mul_zero, add_zero, eval_one] at this
        exact zero_ne_one this
      have h1 := φ.ordPoint_comap (.some x₀ y₀ h) hgx
      rw [Isogeny.pointMap_mulIsogeny, hT, hordx, hx, ordPoint_div E _ hb ha,
        ordPoint_some_poly_of_eval_ne E h hΦe] at h1
      linarith
    · exact ordPoint_some_poly_of_eval_ne E h (fun hz => hT ((zsmul_eq_zero_iff E h n).mpr hz))

  have hfin : Set.Finite {T : E.toAffine.Point | n • T = 0} := by
    have : Finite φ.pointHom.ker := φ.finite_ker
    have h2 : ({T : E.toAffine.Point | n • T = 0} : Set E.toAffine.Point) = φ.pointHom.ker := by
      ext T; exact (hker T).symm
    rw [h2]
    exact Set.toFinite _
  set S := hfin.toFinset
  have hcard : Nat.card φ.pointHom.ker = S.card := by
    rw [← Nat.card_eq_card_finite_toFinset hfin]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun T => hker T)
  have h0S : (0 : E.toAffine.Point) ∈ S := by simp [S]
  set D : CurveDivisor E := (∑ T ∈ S.erase 0, Finsupp.single T (2 * (e : ℤ))) +
    Finsupp.single 0 (-2 * ((E.ΨSq n).natDegree : ℤ))
  have hD : divisorOf E a = D := by
    ext P
    rw [divisorOf_apply]
    simp only [D, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hP : P = 0
    · subst hP
      rw [Finset.sum_eq_zero (fun T hT => if_neg (Finset.ne_of_mem_erase hT)), if_pos rfl, zero_add,
        ordPoint_zero_poly E hΨ0]
    · rw [if_neg (Ne.symm hP), add_zero, Finset.sum_ite_eq']
      obtain ⟨h, hP'⟩ := eq_some_xOf_yOf E hP
      have hmem : P ∈ S.erase 0 ↔ n • P = 0 := by simp [S, hP]
      rw [hP', hA h, ← hP']
      by_cases hT : n • P = 0
      · rw [if_pos hT, if_pos (hmem.mpr hT)]
      · rw [if_neg hT, if_neg (fun h' => hT (hmem.mp h'))]
  have hdeg := divisorDegree_divisorOf E ha
  rw [hD, map_add, map_sum, divisorDegree_single] at hdeg
  simp only [divisorDegree_single, Finset.sum_const, Finset.card_erase_of_mem h0S, smul_eq_mul] at hdeg
  have hS : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  rw [hcard]
  rw [nsmul_eq_mul, Nat.cast_sub hS] at hdeg
  have h2 : 2 * ((e : ℤ) * S.card) = 2 * ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast at hdeg hO ⊢
    linear_combination hdeg + 2 * hO
  have h3 : (e : ℤ) * S.card = ((n.natAbs ^ 2 : ℕ) : ℤ) := by linarith
  exact_mod_cast h3
end GroundTheory.Arith.Abelian

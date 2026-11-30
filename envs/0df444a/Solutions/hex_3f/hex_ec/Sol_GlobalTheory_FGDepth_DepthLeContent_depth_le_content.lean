-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthLeContent.depth_le_content
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:05.722273+00:00
-- url     : https://prove2.me/submissions/80518b0a-d24b-4243-a6d8-2e079f305779

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
import Theorems.hex_c8.hex_49.Thm_GlobalTheory_FGDepth_DepthLeContent_lead_prod
import Theorems.hex_36.hex_88.Thm_GlobalTheory_FGDepth_DepthLeContent_isInt_smul_X
import Theorems.hex_a3.hex_28.Thm_GlobalTheory_FGDepth_DepthLeContent_isInt_prod
import Theorems.hex_a1.hex_e8.Thm_GlobalTheory_FGDepth_DepthLeContent_coeff_single_exp
import Theorems.hex_74.hex_d2.Thm_GlobalTheory_FormalSeries_coeff_eq_of_le_order_sub
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_FormalSeries_coeff_single_subst
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_1b.hex_bd.Thm_GlobalTheory_FormalSeries_two_le_order_iff
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_T_exists_integral_dual_frame_of_isSatFrame
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_formalGroupExp_twoSided_inverse_unique
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.DepthLeContent
noncomputable section
namespace GlobalTheory.FGDepth.DepthLeContent
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ))
    (κ : Type) [Fintype κ] [DecidableEq κ] (d n : κ → ℕ) (G : ∀ b, LogFGL v (d b))
    (u : ∀ b, Fin (n b) → Fin (d b) → C) (P : MvPolynomial (Σ b, Fin (n b)) C) (D : ℕ),
    P.IsHomogeneous D → (∀ b, IsSatFrame v (u b)) →
      depth G (ι := fun b => Fin (n b)) u P ≤ content v P := by
  intro C _ _ v κ _ _ d n G u P D hP hu
  classical
  choose l hlint hldual using fun b => GlobalTheory.T.exists_integral_dual_frame_of_isSatFrame C v (n b) (d b) (u b) (hu b)
  have hexp : ∀ b, IsExp (G b) (expOf (G b)) := fun b => (GlobalTheory.T.formalGroupExp_twoSided_inverse_unique C v (d b) (G b)).1
  have hlin0 : ∀ b (e : Fin (d b)), constantCoeff
      (∑ a, u b a e • (X ⟨b, a⟩ : MvPowerSeries (Σ b, Fin (n b)) C)) = 0 := by
    intro b e; simp
  have hlin1 : ∀ b (e : Fin (d b)) (y : Σ b, Fin (n b)), coeff (Finsupp.single y 1)
      (∑ a, u b a e • (X ⟨b, a⟩ : MvPowerSeries (Σ b, Fin (n b)) C)) =
        ∑ a, u b a e * if y = ⟨b, a⟩ then 1 else 0 := by
    intro b e y
    simp only [map_sum, coeff_smul, coeff_X, Finsupp.single_left_inj one_ne_zero, smul_eq_mul]
  set A := expAlong G u with hAdef
  have hA0 : ∀ x, constantCoeff (A x) = 0 := fun x =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (hlin0 x.1)) (hlin0 x.1)
      ((hexp x.1).1 x.2)
  have hA1 : ∀ x y, coeff (Finsupp.single y 1) (A x) =
      ∑ a, u x.1 a x.2 * if y = ⟨x.1, a⟩ then 1 else 0 := by
    intro x y
    show coeff (Finsupp.single y 1) (subst _ (expOf (G x.1) x.2)) = _
    rw [GlobalTheory.FormalSeries.coeff_single_subst (hlin0 x.1)]
    simp only [coeff_single_exp (G x.1) (hexp x.1), hlin1, smul_eq_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  set Y : (Σ b, Fin (n b)) → MvPowerSeries (Σ b, Fin (n b)) C :=
    fun y => ∑ e, l y.1 y.2 e • A ⟨y.1, e⟩ with hYdef
  have hY : ∀ y, 2 ≤ (Y y - X y).order := by
    intro y
    rw [GlobalTheory.FormalSeries.two_le_order_iff]
    refine ⟨by simp [hYdef, hA0], fun z => ?_⟩
    rw [map_sub, hYdef]
    simp only [map_sum, coeff_smul, hA1, smul_eq_mul, coeff_X,
      Finsupp.single_left_inj one_ne_zero]
    simp_rw [Finset.mul_sum]
    rw [sub_eq_zero]
    have key : ∀ a : Fin (n y.1), ∑ e, l y.1 y.2 e * (u y.1 a e * if z = ⟨y.1, a⟩ then (1 : C) else 0)
        = (if y.2 = a then 1 else 0) * if z = ⟨y.1, a⟩ then 1 else 0 := by
      intro a
      rw [← hldual y.1 y.2 a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    have key2 : ∑ e : Fin (d y.1), ∑ a : Fin (n y.1),
        l y.1 y.2 e * (u y.1 a e * if z = ⟨y.1, a⟩ then (1 : C) else 0) = if z = y then 1 else 0 := by
      rw [Finset.sum_comm]
      simp_rw [key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact key2
  have hAs : HasSubst A := hasSubst_of_constantCoeff_zero hA0
  unfold content
  refine le_iInf₂ fun α hα => ?_
  set L : (Σ b, Fin (n b)) → MvPowerSeries (Σ b, Fin (d b)) C :=
    fun y => ∑ e, l y.1 y.2 e • X ⟨y.1, e⟩ with hLdef
  have hLint : ∀ y, MvIsInt v (L y) := fun y =>
    (intSub v _).sum_mem fun e _ => isInt_smul_X v (hlint y.1 y.2 e) _
  set f := α.prod fun y k => L y ^ k with hfdef
  have hfint : MvIsInt v f := isInt_prod v L hLint α
  have hsub : subst A f = α.prod fun y k => Y y ^ k := by
    rw [hfdef, ← coe_substAlgHom hAs, map_finsuppProd]
    simp only [map_pow, hLdef, hYdef, map_sum, map_smul, substAlgHom_X]
  have hord := lead_prod Y hY α
  rw [← hsub] at hord
  have hdeg : ∀ β ∈ P.support, β.degree = D := fun β hβ => by
    have := hP (MvPolynomial.mem_support_iff.mp hβ)
    rw [← this, Finsupp.degree_eq_weight_one]; rfl
  have hval : derivAt0 P (subst A f) = P.coeff α * mfact α := by
    unfold derivAt0
    rw [Finset.sum_eq_single α]
    · rw [GlobalTheory.FormalSeries.coeff_eq_of_le_order_sub hord (Nat.lt_succ_self _),
        coeff_monomial_same, mul_one]
    · intro β hβ hne
      rw [GlobalTheory.FormalSeries.coeff_eq_of_le_order_sub hord
        (by rw [hdeg β hβ, ← hdeg α hα]; exact Nat.lt_succ_self _), coeff_monomial,
        if_neg hne, mul_zero]
    · intro h; exact absurd hα h
  unfold depth
  refine (iInf_le _ ⟨f, hfint⟩).trans (le_of_eq ?_)
  rw [← hAdef, hval]
end GlobalTheory.FGDepth.DepthLeContent

-- Prove2me | Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
-- name    : Nikodym_LowerBound_Algebra_Homogenization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:26:17.469368+00:00
-- url     : https://prove2.me/theorems/39c73c3a-5a59-5794-9896-da424fe051b1
-- title:
--   Homogenization
-- statement:
--   Definitions and structural lemmas for Homogenization, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le
import Theorems.hex_ab.hex_7d.Thm_Nikodym_LowerBound_degree_eq_of_isHomogeneous
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
import Theorems.hex_69.hex_d0.Thm_Nikodym_LowerBound_monomial_mem_restrictTotalDegree
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
section Finsupp
theorem degree_cons {n : ℕ} (y : ℕ) (s : Fin n →₀ ℕ) :
    (Finsupp.cons y s).degree = y + s.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
  simp only [Finsupp.cons_succ]
theorem degree_eq_zero_add_degree_tail {n : ℕ} (β : Fin (n + 1) →₀ ℕ) :
    β.degree = β 0 + β.tail.degree := by
  conv_lhs => rw [← Finsupp.cons_tail β]
  rw [degree_cons]
theorem degree_tail_le {n : ℕ} (β : Fin (n + 1) →₀ ℕ) : β.tail.degree ≤ β.degree := by
  rw [degree_eq_zero_add_degree_tail β]
  exact Nat.le_add_left _ _
end Finsupp
section Dehom
noncomputable def dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K :=
  aeval (Fin.cases 1 X)
@[simp]
theorem dehom_X_zero : dehom (X 0 : MvPolynomial (Fin (d + 1)) K) = 1 := by
  simp [dehom]
@[simp]
theorem dehom_X_succ (i : Fin d) : dehom (X i.succ : MvPolynomial (Fin (d + 1)) K) = X i := by
  simp [dehom]
@[simp]
theorem dehom_C (a : K) : dehom (C a : MvPolynomial (Fin (d + 1)) K) = C a := by
  simp [dehom, algebraMap_eq]
theorem dehom_monomial (β : Fin (d + 1) →₀ ℕ) (c : K) :
    dehom (monomial β c) = monomial β.tail c := by
  rw [dehom, aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_succ]
  simp [Finsupp.tail_apply]
theorem dehom_rename_succ (F : MvPolynomial (Fin d) K) : dehom (rename Fin.succ F) = F := by
  rw [dehom, aeval_rename]
  have : (Fin.cases 1 X ∘ Fin.succ : Fin d → MvPolynomial (Fin d) K) = X := by
    funext i
    simp
  rw [this, aeval_X_left_apply]
theorem dehom_surjective : Function.Surjective (dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] _) :=
  fun F ↦ ⟨rename Fin.succ F, dehom_rename_succ F⟩
theorem dehom_mem_restrictTotalDegree {t : ℕ} {G : MvPolynomial (Fin (d + 1)) K}
    (hG : G.IsHomogeneous t) : dehom G ∈ restrictTotalDegree (Fin d) K t := by
  rw [G.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ ↦ ?_
  rw [dehom_monomial]
  exact monomial_mem_restrictTotalDegree
    ((degree_tail_le β).trans (degree_eq_of_isHomogeneous hG hβ).le) _
end Dehom
section HomogenizeTo
noncomputable def homogenizeTo (t : ℕ) (F : MvPolynomial (Fin d) K) :
    MvPolynomial (Fin (d + 1)) K :=
  ∑ α ∈ F.support, monomial (Finsupp.cons (t - α.degree) α) (F.coeff α)
theorem homogenizeTo_eq_sum (t : ℕ) (F : MvPolynomial (Fin d) K) :
    homogenizeTo t F =
      (AddMonoidAlgebra.coeff F).sum fun α c ↦ monomial (Finsupp.cons (t - α.degree) α) c :=
  sum_def.symm
theorem homogenizeTo_add (t : ℕ) (F G : MvPolynomial (Fin d) K) :
    homogenizeTo t (F + G) = homogenizeTo t F + homogenizeTo t G := by
  simp only [homogenizeTo_eq_sum, AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' ?_ ?_
  · intro α
    exact map_zero _
  · intro α b₁ b₂
    exact map_add _ _ _
theorem homogenizeTo_smul (t : ℕ) (a : K) (F : MvPolynomial (Fin d) K) :
    homogenizeTo t (a • F) = a • homogenizeTo t F := by
  simp only [homogenizeTo_eq_sum, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ map_zero _), Finsupp.smul_sum]
  simp only [smul_monomial]
@[simp]
theorem homogenizeTo_monomial (t : ℕ) (α : Fin d →₀ ℕ) (c : K) :
    homogenizeTo t (monomial α c) = monomial (Finsupp.cons (t - α.degree) α) c := by
  rw [homogenizeTo_eq_sum, ← single_eq_monomial, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (map_zero _)
noncomputable def homogenizeToₗ (t : ℕ) :
    MvPolynomial (Fin d) K →ₗ[K] MvPolynomial (Fin (d + 1)) K where
  toFun := homogenizeTo t
  map_add' := homogenizeTo_add t
  map_smul' := homogenizeTo_smul t
@[simp]
theorem homogenizeToₗ_apply (t : ℕ) (F : MvPolynomial (Fin d) K) :
    homogenizeToₗ t F = homogenizeTo t F :=
  rfl
theorem dehom_homogenizeTo (t : ℕ) (F : MvPolynomial (Fin d) K) :
    dehom (homogenizeTo t F) = F := by
  rw [homogenizeTo, map_sum]
  simp only [dehom_monomial, Finsupp.tail_cons]
  exact F.as_sum.symm
theorem isHomogeneous_homogenizeTo {t : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.totalDegree ≤ t) : (homogenizeTo t F).IsHomogeneous t := by
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _ ?_
  have h1 : α.degree ≤ F.totalDegree := le_totalDegree hα
  rw [degree_cons]
  omega
theorem homogenizeTo_dehom {t : ℕ} {G : MvPolynomial (Fin (d + 1)) K} (hG : G.IsHomogeneous t) :
    homogenizeTo t (dehom G) = G := by
  conv_lhs => rw [G.as_sum, map_sum, ← homogenizeToₗ_apply, map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [homogenizeToₗ_apply, dehom_monomial, homogenizeTo_monomial]
  have h1 := degree_eq_of_isHomogeneous hG hβ
  have h2 := degree_eq_zero_add_degree_tail β
  have h3 : t - β.tail.degree = β 0 := by omega
  rw [h3, Finsupp.cons_tail]
noncomputable def dehomEquiv (t : ℕ) :
    homogeneousSubmodule (Fin (d + 1)) K t ≃ₗ[K] restrictTotalDegree (Fin d) K t :=
  LinearEquiv.ofLinear
    ((dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K).toLinearMap.restrict
      fun G hG ↦ show dehom.toLinearMap G ∈ restrictTotalDegree (Fin d) K t from
        dehom_mem_restrictTotalDegree ((mem_homogeneousSubmodule _ _).mp hG))
    ((homogenizeToₗ t).restrict
      fun F hF ↦ show homogenizeToₗ t F ∈ homogeneousSubmodule (Fin (d + 1)) K t from
        (mem_homogeneousSubmodule _ _).mpr
          (isHomogeneous_homogenizeTo (mem_restrictTotalDegree_iff.mp hF)))
    (LinearMap.ext fun F ↦ Subtype.ext (by
      rw [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.restrict_apply,
        LinearMap.id_apply, Subtype.coe_mk, Subtype.coe_mk, AlgHom.toLinearMap_apply,
        homogenizeToₗ_apply]
      exact dehom_homogenizeTo t F.1))
    (LinearMap.ext fun G ↦ Subtype.ext (by
      rw [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.restrict_apply,
        LinearMap.id_apply, Subtype.coe_mk, Subtype.coe_mk, AlgHom.toLinearMap_apply,
        homogenizeToₗ_apply]
      exact homogenizeTo_dehom ((mem_homogeneousSubmodule _ _).mp G.2)))
@[simp]
theorem coe_dehomEquiv_apply (t : ℕ) (G : homogeneousSubmodule (Fin (d + 1)) K t) :
    (dehomEquiv t G : MvPolynomial (Fin d) K) = dehom G :=
  rfl
@[simp]
theorem coe_dehomEquiv_symm_apply (t : ℕ) (F : restrictTotalDegree (Fin d) K t) :
    ((dehomEquiv t).symm F : MvPolynomial (Fin (d + 1)) K) = homogenizeTo t F :=
  rfl
end HomogenizeTo
section Homogenization
noncomputable def homogenization (I : Ideal (MvPolynomial (Fin d) K)) :
    Ideal (MvPolynomial (Fin (d + 1)) K) :=
  ((I.comap dehom).homogeneousCore (homogeneousSubmodule (Fin (d + 1)) K)).toIdeal
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
instance homogenization_isPrime [I.IsPrime] : (homogenization I).IsPrime :=
  Ideal.IsPrime.homogeneousCore (Ideal.IsPrime.comap dehom)
end Homogenization
section HilbertFunction
variable (I : Ideal (MvPolynomial (Fin d) K))
end HilbertFunction
section Dimension
noncomputable def quotientComapDehomEquiv (I : Ideal (MvPolynomial (Fin d) K)) :
    (MvPolynomial (Fin (d + 1)) K ⧸ I.comap dehom) ≃ₐ[K] MvPolynomial (Fin d) K ⧸ I :=
  (Ideal.quotientEquivAlgOfEq K (by
      ext G
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem])).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ K I).comp dehom)
      (Ideal.Quotient.mkₐ_surjective K I |>.comp dehom_surjective))
end Dimension
end Nikodym.LowerBound



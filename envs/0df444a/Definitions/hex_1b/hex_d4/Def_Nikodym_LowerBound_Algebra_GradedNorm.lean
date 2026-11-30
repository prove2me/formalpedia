-- Prove2me | Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
-- name    : Nikodym_LowerBound_Algebra_GradedNorm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:37:53.615928+00:00
-- url     : https://prove2.me/theorems/1bd4bc37-2ef6-5f32-a65e-2c1ea4f2a5a4
-- title:
--   Graded Norm
-- statement:
--   Definitions and structural lemmas for Graded Norm, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
section ScaleEquiv
variable {K : Type*} [CommSemiring K] {σ : Type*}
noncomputable def scaleEquiv (u : Kˣ) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ C (u : K) * X i) (aeval fun i ↦ C ((u⁻¹ : Kˣ) : K) * X i)
    (by ext i; simp [algebraMap_eq, ← mul_assoc, ← C_mul])
    (by ext i; simp [algebraMap_eq, ← mul_assoc, ← C_mul])
variable (u : Kˣ)
theorem scaleEquiv_apply (F : MvPolynomial σ K) :
    scaleEquiv u F = aeval (fun i ↦ C (u : K) * X i) F :=
  rfl
theorem scaleEquiv_symm_apply (F : MvPolynomial σ K) :
    (scaleEquiv u).symm F = scaleEquiv u⁻¹ F :=
  rfl
@[simp]
theorem scaleEquiv_X (i : σ) : scaleEquiv u (X i) = C (u : K) * X i :=
  aeval_X _ i
@[simp]
theorem scaleEquiv_C (a : K) : scaleEquiv u (C a : MvPolynomial σ K) = C a := by
  rw [scaleEquiv_apply, aeval_C, algebraMap_eq]
theorem scaleEquiv_monomial (α : σ →₀ ℕ) (a : K) :
    scaleEquiv u (monomial α a) = monomial α ((u : K) ^ α.degree * a) := by
  rw [scaleEquiv_apply, aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply]
  simp_rw [mul_pow, ← C_pow, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← C_mul_monomial, monomial_eq, Finsupp.prod, mul_left_comm]
theorem coeff_scaleEquiv (F : MvPolynomial σ K) (α : σ →₀ ℕ) :
    (scaleEquiv u F).coeff α = (u : K) ^ α.degree * F.coeff α := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  simp_rw [scaleEquiv_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq', ← mul_ite_zero]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]
theorem scaleEquiv_apply_isHomogeneous {F : MvPolynomial σ K} {t : ℕ} (hF : F.IsHomogeneous t) :
    scaleEquiv u F = C ((u : K) ^ t) * F := by
  ext α
  rw [coeff_scaleEquiv, coeff_C_mul]
  by_cases h : F.coeff α = 0
  · rw [h, mul_zero, mul_zero]
  · have hα : α.degree = t := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF h
    rw [hα]
theorem scaleEquiv_mem_of_mem {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) {G : MvPolynomial σ K} (hG : G ∈ J) :
    scaleEquiv u G ∈ J := by
  rw [← sum_homogeneousComponent G, map_sum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [scaleEquiv_apply_isHomogeneous u (homogeneousComponent_isHomogeneous i G)]
  exact J.mul_mem_left _ (homogeneousComponent_mem_of_mem hJ hG i)
theorem scaleEquiv_map_eq_of_isHomogeneous {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) :
    J.map (scaleEquiv (σ := σ) u : MvPolynomial σ K →+* MvPolynomial σ K) = J := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun G hG ↦ ?_) fun G hG ↦ ?_
  · exact scaleEquiv_mem_of_mem u hJ hG
  · have h := Ideal.mem_map_of_mem (scaleEquiv (σ := σ) u : MvPolynomial σ K →+* MvPolynomial σ K)
      (scaleEquiv_mem_of_mem u⁻¹ hJ hG)
    rwa [RingHom.coe_coe, ← scaleEquiv_symm_apply, AlgEquiv.apply_symm_apply] at h
end ScaleEquiv
section ScaleEquivField
variable {K : Type*} [Field K] {σ : Type*}
end ScaleEquivField
section Norm
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
noncomputable def scaleQuotEquiv (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (u : Kˣ) :
    (MvPolynomial (Fin n) K ⧸ J) ≃ₐ[K] MvPolynomial (Fin n) K ⧸ J :=
  Ideal.quotientEquivAlg J J (scaleEquiv u) (scaleEquiv_map_eq_of_isHomogeneous u hJh).symm
end Norm
end Nikodym.LowerBound



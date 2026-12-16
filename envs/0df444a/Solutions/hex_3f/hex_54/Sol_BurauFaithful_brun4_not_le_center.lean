-- Prove2me | solution 1 for BurauFaithful.brun4_not_le_center
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:57:17.140488+00:00
-- url     : https://prove2.me/submissions/d308bbd7-def7-41e5-9d30-f95ba70423cf

import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo
import Theorems.hex_47.hex_9d.Thm_BraidsLinksMCG_cor_1_8_3_artin_representation_faithful

set_option autoImplicit false
set_option maxRecDepth 100000

open BraidsLinksMCG BurauFaithful

namespace Brun4Aux

abbrev B4 := ArtinBraidGroup 4

/-- A faithful Artin representation `B₄ → Aut(F₄)`. -/
noncomputable def xi : B4 →* MulAut (FreeGroup (Fin 4)) :=
  (cor_1_8_3_artin_representation_faithful 4).choose

lemma xi_sigma (i : Fin 3) (w : FreeGroup (Fin 4)) : xi (sigma i) w = artinEndo 4 i w :=
  (cor_1_8_3_artin_representation_faithful 4).choose_spec.1 i w

lemma xi_injective : Function.Injective xi :=
  (cor_1_8_3_artin_representation_faithful 4).choose_spec.2

/-- Inverse of Artin's endomorphism for `σ_{i+1}`: `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`. -/
def artinInv (i : Fin 3) : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  FreeGroup.lift fun j : Fin 4 =>
    if j = strandIdx (n := 4) i then FreeGroup.of (strandIdxSucc (n := 4) i)
    else if j = strandIdxSucc (n := 4) i then
      (FreeGroup.of (strandIdxSucc (n := 4) i))⁻¹ * FreeGroup.of (strandIdx (n := 4) i) *
        FreeGroup.of (strandIdxSucc (n := 4) i)
    else FreeGroup.of j

lemma artinEndo_comp_inv (i : Fin 3) : (artinEndo 4 i).comp (artinInv i) = MonoidHom.id _ := by
  ext j
  fin_cases i <;> fin_cases j <;> decide

lemma xi_sigma_inv (i : Fin 3) (w : FreeGroup (Fin 4)) : xi (sigma i)⁻¹ w = artinInv i w := by
  apply (xi (sigma i)).injective
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, xi_sigma]
  exact (DFunLike.congr_fun (artinEndo_comp_inv i) w).symm

lemma xi_mul_apply (a b : B4) (w : FreeGroup (Fin 4)) : xi (a * b) w = xi a (xi b w) := by
  rw [map_mul, MulAut.mul_apply]

lemma eq_of_gens {x y : B4} (h : ∀ j : Fin 4, xi x (FreeGroup.of j) = xi y (FreeGroup.of j)) :
    x = y := by
  apply xi_injective
  have : (xi x).toMonoidHom = (xi y).toMonoidHom := FreeGroup.ext_hom _ _ h
  ext w
  exact DFunLike.congr_fun this w

/-- `A₁₃ = (sigma 1 : B4) (sigma 0 : B4)² (sigma 1 : B4)⁻¹`. -/
def A13 : B4 := sigma 1 * (sigma 0 * sigma 0) * (sigma 1)⁻¹

/-- `A₂₃ = (sigma 1 : B4)²`. -/
def A23 : B4 := sigma 1 * sigma 1

/-- The commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def cm (a b : B4) : B4 := a * b * a⁻¹ * b⁻¹

/-- The Brunnian braid `β = [[A₁₃, A₂₃], A₃₄]`. -/
def beta : B4 := cm (cm A13 A23) pureA34

/-- The normalizer of `K₄` in `B₄`. -/
abbrev Nz : Subgroup B4 := Subgroup.normalizer (pointPush4 : Set B4)

/-- Coset representatives of the stabilizer of the fourth puncture. -/
def RS : Set B4 := {1, sigma 2, sigma 2 * sigma 1, sigma 2 * sigma 1 * sigma 0}

end Brun4Aux

open Brun4Aux




namespace Brun4Aux

lemma hKa1 : pureA14 ∈ pointPush4 := Subgroup.subset_closure (by simp)
lemma hKa2 : pureA24 ∈ pointPush4 := Subgroup.subset_closure (by simp)
lemma hKa3 : pureA34 ∈ pointPush4 := Subgroup.subset_closure (by simp)
lemma hNa1 : pureA14 ∈ Nz := Subgroup.le_normalizer hKa1
lemma hNa2 : pureA24 ∈ Nz := Subgroup.le_normalizer hKa2
lemma hNa3 : pureA34 ∈ Nz := Subgroup.le_normalizer hKa3

lemma conj_mem_of_gens (g : B4)
    (h : ∀ a ∈ ({pureA14, pureA24, pureA34} : Set B4), g * a * g⁻¹ ∈ pointPush4) :
    ∀ x ∈ pointPush4, g * x * g⁻¹ ∈ pointPush4 := by
  have hle : pointPush4 ≤ pointPush4.comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).2 (fun a ha => by simpa [MulAut.conj_apply] using h a ha)
  intro x hx
  simpa [MulAut.conj_apply] using hle hx

lemma mem_Nz (g : B4)
    (h1 : ∀ a ∈ ({pureA14, pureA24, pureA34} : Set B4), g * a * g⁻¹ ∈ pointPush4)
    (h2 : ∀ a ∈ ({pureA14, pureA24, pureA34} : Set B4), g⁻¹ * a * g ∈ pointPush4) : g ∈ Nz := by
  refine Subgroup.mem_normalizer_iff.mpr ?_
  intro x
  refine ⟨conj_mem_of_gens g h1 x, fun hx => ?_⟩
  have := conj_mem_of_gens g⁻¹ (by simpa using h2) _ hx
  simpa [mul_assoc] using this

lemma hs1 : (sigma 0 : B4) ∈ Nz := by
  apply mem_Nz
  · rintro a (rfl | rfl | rfl)
    · rw [show (sigma 0 : B4) * pureA14 * ((sigma 0 : B4))⁻¹ = pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa2
    · rw [show (sigma 0 : B4) * pureA24 * ((sigma 0 : B4))⁻¹ = pureA24⁻¹ * pureA14 * pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
      exact mul_mem (mul_mem (inv_mem hKa2) hKa1) hKa2
    · rw [show (sigma 0 : B4) * pureA34 * ((sigma 0 : B4))⁻¹ = pureA34 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa3
  · rintro a (rfl | rfl | rfl)
    · rw [show ((sigma 0 : B4))⁻¹ * pureA14 * (sigma 0 : B4) = pureA14 * pureA24 * pureA14⁻¹ by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
      exact mul_mem (mul_mem hKa1 hKa2) (inv_mem hKa1)
    · rw [show ((sigma 0 : B4))⁻¹ * pureA24 * (sigma 0 : B4) = pureA14 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa1
    · rw [show ((sigma 0 : B4))⁻¹ * pureA34 * (sigma 0 : B4) = pureA34 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa3

lemma hs2 : (sigma 1 : B4) ∈ Nz := by
  apply mem_Nz
  · rintro a (rfl | rfl | rfl)
    · rw [show (sigma 1 : B4) * pureA14 * ((sigma 1 : B4))⁻¹ = pureA14 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa1
    · rw [show (sigma 1 : B4) * pureA24 * ((sigma 1 : B4))⁻¹ = pureA34 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa3
    · rw [show (sigma 1 : B4) * pureA34 * ((sigma 1 : B4))⁻¹ = pureA34⁻¹ * pureA24 * pureA34 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
      exact mul_mem (mul_mem (inv_mem hKa3) hKa2) hKa3
  · rintro a (rfl | rfl | rfl)
    · rw [show ((sigma 1 : B4))⁻¹ * pureA14 * (sigma 1 : B4) = pureA14 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa1
    · rw [show ((sigma 1 : B4))⁻¹ * pureA24 * (sigma 1 : B4) = pureA24 * pureA34 * pureA24⁻¹ by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
      exact mul_mem (mul_mem hKa2 hKa3) (inv_mem hKa2)
    · rw [show ((sigma 1 : B4))⁻¹ * pureA34 * (sigma 1 : B4) = pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]; exact hKa2

lemma rep0_mem : (1 : B4) ∈ RS := by simp [RS]
lemma rep1_mem : (sigma 2 : B4) ∈ RS := by simp [RS]
lemma rep2_mem : (sigma 2 : B4) * (sigma 1 : B4) ∈ RS := by simp [RS]
lemma rep3_mem : (sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4) ∈ RS := by simp [RS]

lemma step_0_s1 : (1) * (sigma 0 : B4) = ((sigma 0 : B4)) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_0_s1i : (1) * ((sigma 0 : B4))⁻¹ = (((sigma 0 : B4))⁻¹) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_0_s2 : (1) * (sigma 1 : B4) = ((sigma 1 : B4)) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_0_s2i : (1) * ((sigma 1 : B4))⁻¹ = (((sigma 1 : B4))⁻¹) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_0_s3 : (1) * (sigma 2 : B4) = (1) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_0_s3i : (1) * ((sigma 2 : B4))⁻¹ = ((pureA34)⁻¹) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s1 : ((sigma 2 : B4)) * (sigma 0 : B4) = ((sigma 0 : B4)) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s1i : ((sigma 2 : B4)) * ((sigma 0 : B4))⁻¹ = (((sigma 0 : B4))⁻¹) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s2 : ((sigma 2 : B4)) * (sigma 1 : B4) = (1) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s2i : ((sigma 2 : B4)) * ((sigma 1 : B4))⁻¹ = (((sigma 1 : B4))⁻¹ * (pureA34)⁻¹ * (sigma 1 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s3 : ((sigma 2 : B4)) * (sigma 2 : B4) = (pureA34) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_1_s3i : ((sigma 2 : B4)) * ((sigma 2 : B4))⁻¹ = (1) * (1) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s1 : ((sigma 2 : B4) * (sigma 1 : B4)) * (sigma 0 : B4) = (1) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s1i : ((sigma 2 : B4) * (sigma 1 : B4)) * ((sigma 0 : B4))⁻¹ = (((sigma 0 : B4))⁻¹ * ((sigma 1 : B4))⁻¹ * (pureA34)⁻¹ * (sigma 1 : B4) * (sigma 0 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s2 : ((sigma 2 : B4) * (sigma 1 : B4)) * (sigma 1 : B4) = (((sigma 1 : B4))⁻¹ * pureA34 * (sigma 1 : B4)) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s2i : ((sigma 2 : B4) * (sigma 1 : B4)) * ((sigma 1 : B4))⁻¹ = (1) * ((sigma 2 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s3 : ((sigma 2 : B4) * (sigma 1 : B4)) * (sigma 2 : B4) = ((sigma 1 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_2_s3i : ((sigma 2 : B4) * (sigma 1 : B4)) * ((sigma 2 : B4))⁻¹ = (((sigma 1 : B4))⁻¹) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s1 : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * (sigma 0 : B4) = (((sigma 0 : B4))⁻¹ * ((sigma 1 : B4))⁻¹ * pureA34 * (sigma 1 : B4) * (sigma 0 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s1i : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * ((sigma 0 : B4))⁻¹ = (1) * ((sigma 2 : B4) * (sigma 1 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s2 : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * (sigma 1 : B4) = ((sigma 0 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s2i : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * ((sigma 1 : B4))⁻¹ = (((sigma 0 : B4))⁻¹) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s3 : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * (sigma 2 : B4) = ((sigma 1 : B4)) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))
lemma step_3_s3i : ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) * ((sigma 2 : B4))⁻¹ = (((sigma 1 : B4))⁻¹) * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4)) := by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))


lemma stepR (r : B4) (hr : r ∈ RS) (i : Fin 3) :
    ∃ u ∈ Nz, ∃ r' ∈ RS, r * (sigma i : B4) = u * r' := by
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i
  · exact ⟨_, hs1, _, rep0_mem, step_0_s1⟩
  · exact ⟨_, hs2, _, rep0_mem, step_0_s2⟩
  · exact ⟨_, one_mem _, _, rep1_mem, step_0_s3⟩
  · exact ⟨_, hs1, _, rep1_mem, step_1_s1⟩
  · exact ⟨_, one_mem _, _, rep2_mem, step_1_s2⟩
  · exact ⟨_, hNa3, _, rep0_mem, step_1_s3⟩
  · exact ⟨_, one_mem _, _, rep3_mem, step_2_s1⟩
  · exact ⟨_, mul_mem (mul_mem (inv_mem hs2) (hNa3)) (hs2), _, rep1_mem, step_2_s2⟩
  · exact ⟨_, hs2, _, rep2_mem, step_2_s3⟩
  · exact ⟨_, mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hs1) (inv_mem hs2)) (hNa3)) (hs2)) (hs1), _, rep2_mem, step_3_s1⟩
  · exact ⟨_, hs1, _, rep3_mem, step_3_s2⟩
  · exact ⟨_, hs2, _, rep3_mem, step_3_s3⟩

lemma stepL (r : B4) (hr : r ∈ RS) (i : Fin 3) :
    ∃ u ∈ Nz, ∃ r' ∈ RS, r * (sigma i : B4)⁻¹ = u * r' := by
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i
  · exact ⟨_, inv_mem hs1, _, rep0_mem, step_0_s1i⟩
  · exact ⟨_, inv_mem hs2, _, rep0_mem, step_0_s2i⟩
  · exact ⟨_, inv_mem hNa3, _, rep1_mem, step_0_s3i⟩
  · exact ⟨_, inv_mem hs1, _, rep1_mem, step_1_s1i⟩
  · exact ⟨_, mul_mem (mul_mem (inv_mem hs2) (inv_mem hNa3)) (hs2), _, rep2_mem, step_1_s2i⟩
  · exact ⟨_, one_mem _, _, rep0_mem, step_1_s3i⟩
  · exact ⟨_, mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hs1) (inv_mem hs2)) (inv_mem hNa3)) (hs2)) (hs1), _, rep3_mem, step_2_s1i⟩
  · exact ⟨_, one_mem _, _, rep1_mem, step_2_s2i⟩
  · exact ⟨_, inv_mem hs2, _, rep2_mem, step_2_s3i⟩
  · exact ⟨_, one_mem _, _, rep2_mem, step_3_s1i⟩
  · exact ⟨_, inv_mem hs1, _, rep3_mem, step_3_s2i⟩
  · exact ⟨_, inv_mem hs2, _, rep3_mem, step_3_s3i⟩

/-- Every braid is `s * r` with `s` normalizing `K₄` and `r` one of the four representatives. -/
lemma factor (g : B4) : ∃ s ∈ Nz, ∃ r ∈ RS, g = s * r := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := braidRels 4))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨1, one_mem _, 1, rep0_mem, (mul_one _).symm⟩
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨s, hs, r, hr, rfl⟩ := ih
    obtain ⟨u, hu, r', hr', he⟩ := stepR r hr i
    show ∃ s' ∈ Nz, ∃ r'' ∈ RS, s * r * sigma i = s' * r''
    exact ⟨s * u, mul_mem hs hu, r', hr', by rw [mul_assoc, he, mul_assoc]⟩
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨s, hs, r, hr, rfl⟩ := ih
    obtain ⟨u, hu, r', hr', he⟩ := stepL r hr i
    show ∃ s' ∈ Nz, ∃ r'' ∈ RS, s * r * (sigma i)⁻¹ = s' * r''
    exact ⟨s * u, mul_mem hs hu, r', hr', by rw [mul_assoc, he, mul_assoc]⟩

lemma conj_cm (r a b : B4) : r * cm a b * r⁻¹ = cm (r * a * r⁻¹) (r * b * r⁻¹) := by
  simp only [cm]; group

lemma cm_left {x y : B4} (hx : x ∈ pointPush4) (hy : y ∈ Nz) : cm x y ∈ pointPush4 := by
  have h := (Subgroup.mem_normalizer_iff.mp hy x⁻¹).mp (inv_mem hx)
  have := mul_mem hx h
  simpa [cm, mul_assoc] using this

lemma cm_right {x y : B4} (hx : x ∈ Nz) (hy : y ∈ pointPush4) : cm x y ∈ pointPush4 := by
  have h := (Subgroup.mem_normalizer_iff.mp hx y).mp hy
  have := mul_mem h (inv_mem hy)
  simpa [cm, mul_assoc] using this

lemma cm_nz {x y : B4} (hx : x ∈ Nz) (hy : y ∈ Nz) : cm x y ∈ Nz := by
  unfold cm; exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)

lemma key (r : B4) (hr : r ∈ RS) : r * beta * r⁻¹ ∈ pointPush4 := by
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [one_mul, inv_one, mul_one, beta]
    refine cm_right (cm_nz ?_ ?_) hKa3
    · unfold A13; exact mul_mem (mul_mem hs2 (mul_mem hs1 hs1)) (inv_mem hs2)
    · unfold A23; exact mul_mem hs2 hs2
  · rw [beta, conj_cm, conj_cm,
      show (sigma 2 : B4) * A13 * ((sigma 2 : B4))⁻¹ = pureA14 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * A23 * ((sigma 2 : B4))⁻¹ = pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * pureA34 * ((sigma 2 : B4))⁻¹ = pureA34 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
    exact cm_right (cm_nz hNa1 hNa2) hKa3
  · rw [beta, conj_cm, conj_cm,
      show (sigma 2 : B4) * (sigma 1 : B4) * A13 * ((sigma 2 : B4) * (sigma 1 : B4))⁻¹ =
        (sigma 0 : B4) * pureA14 * (sigma 0 : B4) * pureA24⁻¹ by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * (sigma 1 : B4) * A23 * ((sigma 2 : B4) * (sigma 1 : B4))⁻¹ = pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * (sigma 1 : B4) * pureA34 * ((sigma 2 : B4) * (sigma 1 : B4))⁻¹ = (sigma 1 : B4) * (sigma 1 : B4) by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
    refine cm_left (cm_right ?_ hKa2) (mul_mem hs2 hs2)
    exact mul_mem (mul_mem (mul_mem hs1 hNa1) hs1) (inv_mem hNa2)
  · rw [beta, conj_cm, conj_cm,
      show (sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4) * A13 * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4))⁻¹ = pureA24 by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4) * A23 * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4))⁻¹ =
        (sigma 0 : B4) * (sigma 0 : B4) by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide)),
      show (sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4) * pureA34 * ((sigma 2 : B4) * (sigma 1 : B4) * (sigma 0 : B4))⁻¹ =
        (sigma 1 : B4) * (sigma 1 : B4) by (apply eq_of_gens; intro j; simp only [pureA14, pureA24, pureA34, Brun4Aux.A13, Brun4Aux.A23, one_mul, mul_one, inv_one, map_one, MulAut.one_apply, mul_inv_rev, inv_inv, xi_mul_apply, xi_sigma, xi_sigma_inv]; all_goals (fin_cases j <;> decide))]
    exact cm_left (cm_left hKa2 (mul_mem hs1 hs1)) (mul_mem hs2 hs2)

lemma beta_mem : beta ∈ brun4 := by
  intro g
  obtain ⟨s, hs, r, hr, rfl⟩ := factor g
  have h := (Subgroup.mem_normalizer_iff.mp hs (r * beta * r⁻¹)).mp (key r hr)
  have e : s * r * beta * (s * r)⁻¹ = s * (r * beta * r⁻¹) * s⁻¹ := by group
  rw [e]; exact h

/-! ### A finite witness: the Hurwitz action on tuples of permutations of `Fin 5` -/

abbrev G5 := Equiv.Perm (Fin 5)

/-- Effect of Artin's automorphism of `σ_{i+1}^{±1}` on a homomorphism `F₄ → G5`, given by the
images of the free generators (Hurwitz move). -/
def mv (T : Fin 4 → G5) (a : Fin 3 × Bool) : Fin 4 → G5 := fun j =>
  if a.2 then
    (if j.val = a.1.val then T ⟨a.1.val, by omega⟩ * T ⟨a.1.val + 1, by omega⟩ * (T ⟨a.1.val, by omega⟩)⁻¹
     else if j.val = a.1.val + 1 then T ⟨a.1.val, by omega⟩ else T j)
  else
    (if j.val = a.1.val then T ⟨a.1.val + 1, by omega⟩
     else if j.val = a.1.val + 1 then
       (T ⟨a.1.val + 1, by omega⟩)⁻¹ * T ⟨a.1.val, by omega⟩ * T ⟨a.1.val + 1, by omega⟩
     else T j)

def actW (T : Fin 4 → G5) : List (Fin 3 × Bool) → (Fin 4 → G5)
  | [] => T
  | a :: l => actW (mv T a) l

lemma actW_cons (T : Fin 4 → G5) (a : Fin 3 × Bool) (l : List (Fin 3 × Bool)) :
    actW T (a :: l) = actW (mv T a) l := rfl

lemma actW_nil (T : Fin 4 → G5) : actW T [] = T := rfl

/-- The braid generator `σ_{i+1}` or its inverse. -/
def gen : Fin 3 × Bool → B4
  | (i, true) => sigma i
  | (i, false) => (sigma i)⁻¹

def wordOf (l : List (Fin 3 × Bool)) : B4 := (l.map gen).prod

lemma lift_xi_gen (T : Fin 4 → G5) (a : Fin 3 × Bool) (y : FreeGroup (Fin 4)) :
    FreeGroup.lift T (xi (gen a) y) = FreeGroup.lift (mv T a) y := by
  obtain ⟨i, b⟩ := a
  have key : ∀ f : FreeGroup (Fin 4) →* FreeGroup (Fin 4),
      (FreeGroup.lift T).comp f = FreeGroup.lift (mv T (i, b)) →
        FreeGroup.lift T (f y) = FreeGroup.lift (mv T (i, b)) y :=
    fun f hf => DFunLike.congr_fun hf y
  cases b
  · simp only [gen, xi_sigma_inv]
    apply key
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [artinInv, mv, strandIdx, strandIdxSucc, FreeGroup.lift_apply_of]
  · simp only [gen, xi_sigma]
    apply key
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [artinEndo, mv, strandIdx, strandIdxSucc, FreeGroup.lift_apply_of]

lemma lift_xi_word (l : List (Fin 3 × Bool)) :
    ∀ (T : Fin 4 → G5) (y : FreeGroup (Fin 4)),
      FreeGroup.lift T (xi (wordOf l) y) = FreeGroup.lift (actW T l) y := by
  induction l with
  | nil => intro T y; simp [wordOf, actW]
  | cons a l ih =>
    intro T y
    simp only [wordOf, List.map_cons, List.prod_cons] at ih ⊢
    rw [xi_mul_apply, lift_xi_gen, ih, actW_cons]

def betaL : List (Fin 3 × Bool) := [(1, true), (0, true), (0, true), (1, false), (1, true), (1, true), (1, true), (0, false), (0, false), (1, false), (1, false), (1, false), (2, true), (2, true), (1, true), (1, true), (1, true), (0, true), (0, true), (1, false), (1, false), (1, false), (1, true), (0, false), (0, false), (1, false), (2, false), (2, false)]

lemma beta_eq : beta = wordOf betaL := by
  simp [wordOf, betaL, gen, beta, cm, A13, A23, pureA34, mul_assoc]

lemma hL_0 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_1 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_2 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_3 : mv ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_4 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_5 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_6 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_7 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_8 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_9 : mv ![Equiv.swap 0 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_10 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_11 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_12 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_13 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hL_14 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_15 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_16 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_17 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_18 : mv ![Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_19 : mv ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_20 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_21 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_22 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_23 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_24 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_25 : mv ![Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_26 : mv ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hL_27 : mv ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (2, false) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 3 4] := by decide
lemma hL_28 : mv ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 3 4] (2, false) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_0 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_1 : mv ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_2 : mv ![Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_3 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_4 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_5 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_6 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_7 : mv ![Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_8 : mv ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_9 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_10 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_11 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_12 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] := by decide
lemma hR_13 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_14 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_15 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_16 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_17 : mv ![Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_18 : mv ![Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (0, true) = ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_19 : mv ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_20 : mv ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_21 : mv ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_22 : mv ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, true) = ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_23 : mv ![Equiv.swap 0 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_24 : mv ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (0, false) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_25 : mv ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (1, false) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] := by decide
lemma hR_26 : mv ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4] (2, false) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hR_27 : mv ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] (2, false) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide
lemma hR_28 : mv ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4] (2, true) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by decide

def T0 : Fin 4 → G5 := ![Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 2 4 * Equiv.swap 3 4]

lemma actL : actW T0 ((2, true) :: betaL) = ![Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4, Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4] := by
  simp only [T0, betaL, List.cons_append, List.nil_append, actW_cons, actW_nil, hL_0, hL_1, hL_2, hL_3, hL_4, hL_5, hL_6, hL_7, hL_8, hL_9, hL_10, hL_11, hL_12, hL_13, hL_14, hL_15, hL_16, hL_17, hL_18, hL_19, hL_20, hL_21, hL_22, hL_23, hL_24, hL_25, hL_26, hL_27, hL_28]

lemma actR : actW T0 (betaL ++ [(2, true)]) = ![Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4] := by
  simp only [T0, betaL, List.cons_append, List.nil_append, actW_cons, actW_nil, hR_0, hR_1, hR_2, hR_3, hR_4, hR_5, hR_6, hR_7, hR_8, hR_9, hR_10, hR_11, hR_12, hR_13, hR_14, hR_15, hR_16, hR_17, hR_18, hR_19, hR_20, hR_21, hR_22, hR_23, hR_24, hR_25, hR_26, hR_27, hR_28]

lemma beta_not_comm : (sigma 2 : B4) * beta ≠ beta * (sigma 2 : B4) := by
  intro hc
  have e1 : (sigma 2 : B4) * beta = wordOf ((2, true) :: betaL) := by
    rw [beta_eq]; simp [wordOf, gen]
  have e2 : beta * (sigma 2 : B4) = wordOf (betaL ++ [(2, true)]) := by
    rw [beta_eq]; simp [wordOf, gen]
  rw [e1, e2] at hc
  have h : FreeGroup.lift T0 (xi (wordOf ((2, true) :: betaL)) (FreeGroup.of 2)) =
      FreeGroup.lift T0 (xi (wordOf (betaL ++ [(2, true)])) (FreeGroup.of 2)) := by rw [hc]
  rw [lift_xi_word, lift_xi_word, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, actL, actR] at h
  revert h; decide

end Brun4Aux

theorem solution : ¬ brun4 ≤ Subgroup.center (BraidsLinksMCG.ArtinBraidGroup 4) := by
  intro h
  exact Brun4Aux.beta_not_comm (Subgroup.mem_center_iff.mp (h Brun4Aux.beta_mem) ((sigma 2 : B4)))

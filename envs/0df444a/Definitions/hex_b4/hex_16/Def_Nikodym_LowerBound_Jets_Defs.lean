-- Prove2me | Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
-- name    : Nikodym_LowerBound_Jets_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:57:54.912399+00:00
-- url     : https://prove2.me/theorems/b416d0c4-0e7d-5f91-bf97-c76192f604a4
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_69.hex_d0.Thm_Nikodym_LowerBound_monomial_mem_restrictTotalDegree

set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
section PointIdeal
noncomputable def pointIdeal (x : Fin d → K) : Ideal (MvPolynomial (Fin d) K) :=
  RingHom.ker (eval x)
variable {x : Fin d → K}
theorem mem_pointIdeal {f : MvPolynomial (Fin d) K} : f ∈ pointIdeal x ↔ eval x f = 0 :=
  RingHom.mem_ker
theorem pointIdeal_zero : pointIdeal (0 : Fin d → K) = idealOfVars (Fin d) K := by
  ext f
  rw [mem_pointIdeal, eval_zero, ← pow_one (idealOfVars (Fin d) K), mem_pow_idealOfVars_iff',
    constantCoeff_eq]
  constructor
  · intro h α hα
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hα
    subst hα
    exact h
  · intro h
    exact h 0 (by simp)
end PointIdeal
section Translate
noncomputable def translate (x : Fin d → K) :
    MvPolynomial (Fin d) K ≃ₐ[K] MvPolynomial (Fin d) K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i - C (x i)) (aeval fun i ↦ X i + C (x i))
    (by ext i; simp [algebraMap_eq]) (by ext i; simp [algebraMap_eq])
variable (x : Fin d → K)
theorem translate_apply (f : MvPolynomial (Fin d) K) :
    translate x f = aeval (fun i ↦ X i - C (x i)) f :=
  rfl
theorem translate_symm_apply (f : MvPolynomial (Fin d) K) :
    (translate x).symm f = aeval (fun i ↦ X i + C (x i)) f :=
  rfl
@[simp]
theorem translate_X (i : Fin d) : translate x (X i) = X i - C (x i) :=
  aeval_X _ i
@[simp]
theorem translate_symm_X (i : Fin d) : (translate x).symm (X i) = X i + C (x i) :=
  aeval_X _ i
@[simp]
theorem translate_C (a : K) : translate x (C a) = C a := by
  rw [translate_apply, aeval_C, algebraMap_eq]
@[simp]
theorem translate_symm_C (a : K) : (translate x).symm (C a) = C a := by
  rw [translate_symm_apply, aeval_C, algebraMap_eq]
theorem eval_zero_comp_translate_symm :
    (eval (0 : Fin d → K)).comp ((translate x).symm : MvPolynomial (Fin d) K →+* _) = eval x := by
  apply ringHom_ext
  · intro a
    simp
  · intro i
    simp
theorem eval_zero_translate_symm (f : MvPolynomial (Fin d) K) :
    eval (0 : Fin d → K) ((translate x).symm f) = eval x f :=
  RingHom.congr_fun (eval_zero_comp_translate_symm x) f
theorem eval_translate (f : MvPolynomial (Fin d) K) :
    eval x (translate x f) = eval (0 : Fin d → K) f := by
  rw [← eval_zero_translate_symm x, AlgEquiv.symm_apply_apply]
theorem pointIdeal_eq_map :
    pointIdeal x = (idealOfVars (Fin d) K).map
      (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) := by
  ext f
  rw [Ideal.mem_map_iff_of_surjective
    (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) (translate x).surjective,
    ← pointIdeal_zero]
  constructor
  · intro hf
    refine ⟨(translate x).symm f, ?_, (translate x).apply_symm_apply f⟩
    rw [mem_pointIdeal] at hf ⊢
    rw [eval_zero_translate_symm]
    exact hf
  · rintro ⟨g, hg, rfl⟩
    rw [mem_pointIdeal] at hg ⊢
    rw [RingHom.coe_coe, eval_translate]
    exact hg
theorem pointIdeal_pow_eq_map (r : ℕ) :
    pointIdeal x ^ r = (idealOfVars (Fin d) K ^ r).map
      (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) := by
  rw [Ideal.map_pow, pointIdeal_eq_map]
theorem sup_pointIdeal_pow_eq_map (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) :
    I ⊔ pointIdeal x ^ r =
      (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) ⊔
        idealOfVars (Fin d) K ^ r).map
          (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) := by
  rw [Ideal.map_sup, Ideal.map_comap_of_surjective
    (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) (translate x).surjective,
    pointIdeal_pow_eq_map]
end Translate
section Origin
theorem map_restrictTotalDegree_eq_top_of_pow_idealOfVars_le {J : Ideal (MvPolynomial (Fin d) K)}
    {r : ℕ} (hJ : idealOfVars (Fin d) K ^ r ≤ J) :
    (restrictTotalDegree (Fin d) K (r - 1)).map (Ideal.Quotient.mkₐ K J).toLinearMap = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro v -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    by_cases hα : α.degree ≤ r - 1
    · exact Submodule.mem_map_of_mem (monomial_mem_restrictTotalDegree hα a)
    · have hmem : monomial α a ∈ J := by
        refine hJ ((mem_pow_idealOfVars_iff _ _).mpr fun β hβ ↦ ?_)
        rw [support_monomial] at hβ
        split_ifs at hβ
        · simp at hβ
        · rw [Finset.mem_singleton] at hβ
          subst hβ
          omega
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
      exact Submodule.zero_mem _
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
theorem finite_quotient_of_pow_idealOfVars_le {J : Ideal (MvPolynomial (Fin d) K)} {r : ℕ}
    (hJ : idealOfVars (Fin d) K ^ r ≤ J) : Module.Finite K (MvPolynomial (Fin d) K ⧸ J) := by
  refine Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ K J).toLinearMap ∘ₗ (restrictTotalDegree (Fin d) K (r - 1)).subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  exact map_restrictTotalDegree_eq_top_of_pow_idealOfVars_le hJ
end Origin
section Jets
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
noncomputable def jetIdeal : Ideal (MvPolynomial (Fin d) K) :=
  I ⊔ pointIdeal x ^ r
abbrev JetSpace : Type _ :=
  MvPolynomial (Fin d) K ⧸ jetIdeal I x r
noncomputable def jetDim : ℕ :=
  Module.finrank K (JetSpace I x r)
theorem jetIdeal_bot : jetIdeal (⊥ : Ideal (MvPolynomial (Fin d) K)) x r = pointIdeal x ^ r :=
  bot_sup_eq _
noncomputable def jetSpaceEquivOrigin :
    (MvPolynomial (Fin d) K ⧸
      (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) ⊔
        idealOfVars (Fin d) K ^ r)) ≃ₐ[K] JetSpace I x r :=
  Ideal.quotientEquivAlg _ _ (translate x) (sup_pointIdeal_pow_eq_map x I r)
instance instModuleFiniteJetSpace : Module.Finite K (JetSpace I x r) :=
  haveI := finite_quotient_of_pow_idealOfVars_le (K := K) (d := d)
    (J := I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) ⊔
      idealOfVars (Fin d) K ^ r) (r := r) le_sup_right
  Module.Finite.equiv (jetSpaceEquivOrigin I x r).toLinearEquiv
instance instModuleFiniteQuotientPointIdealPow :
    Module.Finite K (MvPolynomial (Fin d) K ⧸ pointIdeal x ^ r) :=
  Module.Finite.equiv (Ideal.quotientEquivAlgOfEq K (jetIdeal_bot x r)).toLinearEquiv
end Jets
end Nikodym.LowerBound



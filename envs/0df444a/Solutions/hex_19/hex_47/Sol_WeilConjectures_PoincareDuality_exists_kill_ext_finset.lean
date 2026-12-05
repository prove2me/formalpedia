-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_kill_ext_finset
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:10.958606+00:00
-- url     : https://prove2.me/submissions/942a77a2-d6ec-494d-8049-a5c0f65d391b

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
import Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
import Theorems.hex_49.hex_6e.Thm_WeilConjectures_PoincareDuality_exists_finite_cover_ext_shriekGen_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_kill_ext_finset`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

theorem isConstructibleTorsion_shriekGen_of_isAffine {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsAffine V] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek_of_isAffine j (isFiniteLocallyConstant_constant V _))

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

theorem ext_shriekGenMap_comp_eq_zero {s : ℕ} (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s)
    (H : (Ext.mk₀ (shriekGenMap ℓ (h₁ ≫ j) h₂ ν)).comp
      ((Ext.mk₀ (shriekGenMap ℓ j h₁ ν)).comp y (zero_add s)) (zero_add s) = 0) :
    (Ext.mk₀ (shriekGenMap ℓ j (h₂ ≫ h₁) ν)).comp y (zero_add s) = 0 := by
  rw [shriekGenMap_comp_eq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, H, Ext.comp_zero]

end Functoriality

/-- Killing finitely many Ext classes on a neighbourhood -/
theorem _root_.solution {U : Scheme.{0}} [IsLocallyNoetherian U] (s ν : ℕ) {V : Scheme.{0}}
    [IsAffine V] (j : V ⟶ U) [AlgebraicGeometry.Etale j] (v : V)
    (S : Finset (Ext (shriekGen ℓ j ν) (qSh ℓ U) (s + 1))) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : AlgebraicGeometry.Etale h), IsAffine W ∧ v ∈ Set.range h ∧
      ∀ y ∈ S, (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add (s + 1)) = 0 := by
  classical
  suffices H : ∀ (n : ℕ) {V : Scheme.{0}} [IsAffine V] (j : V ⟶ U) [AlgebraicGeometry.Etale j]
      (v : V) (S : Finset (Ext (shriekGen ℓ j ν) (qSh ℓ U) (s + 1))), S.card ≤ n →
      ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : AlgebraicGeometry.Etale h), IsAffine W ∧
        v ∈ Set.range h ∧ ∀ y ∈ S, (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add (s + 1)) = 0
    from H _ j v S le_rfl
  intro n
  induction n with
  | zero =>
    intro V _ j _ v S hS
    rw [Nat.le_zero, Finset.card_eq_zero] at hS
    subst hS
    exact ⟨V, 𝟙 V, inferInstance, inferInstance, ⟨v, rfl⟩, fun y hy ↦ absurd hy (by simp)⟩
  | succ n ih =>
    intro V _ j _ v S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨V, 𝟙 V, inferInstance, inferInstance, ⟨v, rfl⟩, fun y hy ↦ absurd hy (by simp)⟩

    have hG := isConstructibleTorsion_shriekGen_of_isAffine ℓ j ν
    obtain ⟨m, Wk, hk, hke, hcov, -, hkill⟩ :=
      exists_finite_cover_ext_shriekGen_eq_zero ℓ j ν hG (s + 1) (by omega) y₀
    have hvc : v ∈ ⋃ k, Set.range (hk k) := hcov.symm ▸ Set.mem_univ v
    obtain ⟨k, w, hw⟩ := Set.mem_iUnion.1 hvc
    haveI := hke k

    obtain ⟨R, ι, hι, ⟨w₁, hw₁⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := w) trivial
    haveI := hι
    let h₁ : Spec R ⟶ V := ι ≫ hk k
    have hy₀' : (Ext.mk₀ (shriekGenMap ℓ j h₁ ν)).comp y₀ (zero_add (s + 1)) = 0 :=
      ext_shriekGenMap_comp_eq_zero ℓ j (hk k) ι ν y₀ (by rw [hkill k, Ext.comp_zero])

    obtain ⟨W, h, hh, hW, ⟨w₂, hw₂⟩, hS'⟩ := ih (h₁ ≫ j) w₁
      ((S.erase y₀).image fun y ↦ (Ext.mk₀ (shriekGenMap ℓ j h₁ ν)).comp y (zero_add (s + 1)))
      (by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem hy₀]
        omega)
    haveI := hh
    refine ⟨W, h ≫ h₁, inferInstance, hW, ⟨w₂, ?_⟩, fun y hy ↦ ?_⟩
    · simp only [h₁, Scheme.Hom.comp_apply, hw₂, hw₁, hw]
    · refine ext_shriekGenMap_comp_eq_zero ℓ j h₁ h ν y ?_
      by_cases hyy : y = y₀
      · subst hyy
        rw [hy₀', Ext.comp_zero]
      · exact hS' _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hyy, hy⟩))

end FundCurve

end WeilConjectures.PoincareDuality
end

end

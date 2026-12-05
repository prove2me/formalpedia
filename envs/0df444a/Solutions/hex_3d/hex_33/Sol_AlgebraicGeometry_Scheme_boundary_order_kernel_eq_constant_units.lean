-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.boundary_order_kernel_eq_constant_units
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:45.141402+00:00
-- url     : https://prove2.me/submissions/54122d98-a8f6-47f7-b68d-7bda22010815

import Mathlib
import Theorems.hex_68.hex_8f.Thm_AlgebraicGeometry_Scheme_Modules_structureSheaf_isInvertible
import Theorems.hex_53.hex_6f.Thm_AlgebraicGeometry_Scheme_boundary_generic_points_finite_and_codim_one_valuation
import Theorems.hex_69.hex_f8.Thm_AlgebraicGeometry_Scheme_exists_extension_of_algebraMap_stalk_eq
import Theorems.hex_a7.hex_56.Thm_AlgebraicGeometry_Scheme_mem_genericPoints_compl_of_coheight_eq_one
import Theorems.hex_8e.hex_d2.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.boundary_order_kernel_eq_constant_units`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Order Opposite

namespace AlgebraicGeometry.Scheme

private lemma extends_global_of_zero_boundary_order
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) [hNonempty : Nonempty U] (f : Γ(X, U)ˣ)
    (hzero : ∀ z : ↥((U : Set X)ᶜ), z ∈ genericPoints ↥((U : Set X)ᶜ) →
      ringKrullDim (X.presheaf.stalk z.1) = 1 →
      X.ord (X.germToFunctionField U (f : Γ(X, U))) z.1 = 0) :
    ∃ t : Γ(X, ⊤),
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t = (f : Γ(X, U)) := by
  classical
  have hgU : genericPoint X ∈ U := by
    obtain ⟨⟨y, hy⟩⟩ := hNonempty
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩
  have hφ0 : X.germToFunctionField U (f : Γ(X, U)) ≠ 0 := by
    intro h
    apply f.isUnit.ne_zero
    apply X.germToFunctionField_injective U
    rw [h, map_zero]

  let S : Set X := {x | ringKrullDim (X.presheaf.stalk x) ≤ 1}
  have hS : ∀ x ∈ S, ∃ g : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField g = X.germToFunctionField U (f : Γ(X, U)) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact ⟨X.presheaf.germ U x hxU f, Scheme.algebraMap_germ_eq_germToFunctionField X hxU _⟩
    have hle : Order.coheight x ≤ 1 := by
      have h := hx
      simp only [S, Set.mem_setOf_eq, ringKrullDim_stalk_eq_coheight] at h
      exact_mod_cast h
    have hne : Order.coheight x ≠ 0 := by
      intro h0
      have hmax := Order.coheight_eq_zero.mp h0
      have hgx : genericPoint X ≤ x := hmax (genericPoint_specializes x)
      apply hxU
      rw [← ((genericPoint_specializes x).antisymm hgx).eq]
      exact hgU
    have hcoh : Order.coheight x = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
    have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, hcoh]; rfl
    have hgen := mem_genericPoints_compl_of_coheight_eq_one U hcoh hxU
    have hord := hzero ⟨x, hxU⟩ hgen hdim
    obtain ⟨hDVR, -⟩ :=
      (boundary_generic_points_finite_and_codim_one_valuation X hNormal U).2 ⟨x, hxU⟩ hgen hdim
    have h1 := (ord_eq_iff hcoh hφ0).mp hord
    change Ring.ordFrac (K := X.functionField) (X.presheaf.stalk x)
      (X.germToFunctionField U (f : Γ(X, U))) = _ at h1
    have h2 : ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation
        X.functionField (X.germToFunctionField U (f : Γ(X, U))))⁻¹ = 1 := by
      rw [← Ring.ordFrac_eq_valuation_inv]
      simpa using h1
    exact IsDiscreteValuationRing.exists_lift_of_le_one (inv_eq_one.mp h2).le

  obtain ⟨W, hUW, s, hSW, hs⟩ := exists_extension_of_algebraMap_stalk_eq X U f S hS
  have hartogs :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
      (X := X) ⊤ W (fun x _ => ⟨inferInstance, hNormal x⟩) (fun x _ hx => hSW x hx)
      (Scheme.Modules.structureSheaf_isInvertible X)
  have key : ∀ (W' : X.Opens) (_ : W' = W) (h : W' ≤ ⊤),
      Function.Bijective (X.presheaf.map (homOfLE h).op) →
        Function.Bijective (X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op) := by
    rintro W' rfl h hb
    exact hb
  obtain ⟨t, ht⟩ := (key (⊤ ⊓ W) (top_inf_eq W) inf_le_left hartogs).2 s
  refine ⟨t, ?_⟩
  rw [← hs, ← ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A unit with no zeros or poles along the boundary is constant -/
theorem _root_.solution
    (k : Type u) [hField : Field k] [hAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (c : X ⟶ Spec (CommRingCat.of k)) [hProper : IsProper c]
    (U : X.Opens) [hNonempty : Nonempty U] :
    let ρ : k →+* Γ(X, U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop ≫
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    ∀ f : Γ(X, U)ˣ,
      (∀ z : ↥((U : Set X)ᶜ), z ∈ genericPoints ↥((U : Set X)ᶜ) →
        ringKrullDim (X.presheaf.stalk z.1) = 1 →
        X.ord (X.germToFunctionField U (f : Γ(X, U))) z.1 = 0) ↔
      ∃ a : kˣ, Units.map ρ.toMonoidHom a = f := by
  dsimp only
  let F := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop
  let r := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed c
  letI globalSectionsField : Field Γ(X, ⊤) := (isField_of_universallyClosed k c).toField
  letI globalSectionsAlgebra : Algebra k Γ(X, ⊤) := F.hom.toAlgebra
  haveI integralGlobalSections : Algebra.IsIntegral k Γ(X, ⊤) := ⟨hF⟩
  have hbij : Function.Bijective F.hom :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))
  intro f
  constructor
  · intro hzero
    obtain ⟨t, ht⟩ := extends_global_of_zero_boundary_order X hNormal U f hzero
    obtain ⟨a, ha⟩ := hbij.2 t
    have hrestrict : r (F a) = (f : Γ(X, U)) := by
      rw [ha]
      exact ht
    have ha0 : a ≠ 0 := by
      intro ha0
      have hf0 : (f : Γ(X, U)) = 0 := by
        simpa [ha0] using hrestrict.symm
      exact f.isUnit.ne_zero hf0
    refine ⟨Units.mk0 a ha0, ?_⟩
    apply Units.ext
    simpa [F, r] using hrestrict
  · rintro ⟨a, rfl⟩ z hz hdim
    haveI instTopNonempty : Nonempty (⊤ : X.Opens) := ⟨⟨z.1, trivial⟩⟩
    have ha : IsUnit (F (a : k)) := a.isUnit.map F.hom
    have hord := X.ord_of_isUnit ha (x := z.1) (by simp : z.1 ∈ (⊤ : X.Opens))
    have heq : X.germToFunctionField U (r (F (a : k))) =
        X.germToFunctionField ⊤ (F (a : k)) := by
      exact X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤))
        (genericPoint X) _ (F (a : k))
    simpa [F, r, heq] using hord

end AlgebraicGeometry.Scheme
end

end

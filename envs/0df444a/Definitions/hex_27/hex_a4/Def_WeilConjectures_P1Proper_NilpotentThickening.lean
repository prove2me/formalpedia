-- Prove2me | Definitions.hex_27.hex_a4.Def_WeilConjectures_P1Proper_NilpotentThickening
-- name    : WeilConjectures_P1Proper_NilpotentThickening
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:39:06.261169+00:00
-- url     : https://prove2.me/theorems/27a4d76e-b68e-5edf-90c4-f02609c68efc
-- title:
--   Base change along a nilpotent thickening: nilpotent kernel, closed immersion, affineness and finiteness
-- statement:
--   Let $J\subseteq C$ be a nilpotent ideal and $g:X_0\to X$ the base change of $\operatorname{Spec}(C/J)\to\operatorname{Spec}C$.
--   - A global section of an ideal $I\subseteq\Gamma(X,\top)$ vanishes on the closed subscheme it defines.
--   - The kernel of $g$ is a nilpotent quasi-coherent ideal and $g$ is a closed immersion.
--   - If $j:Y_0\to Y$ is the base change of $\operatorname{Spec}(C/J)\to\operatorname{Spec}C$ and $Y_0\to X_0$ is affine (resp. finite), then $Y\to X$ is affine (resp. finite).
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along a nilpotent thickening: nilpotent kernel, closed immersion, affineness and finiteness -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

universe u

lemma subschemeι_appTop_ofIdealTop_eq_zero {X : Scheme.{u}} (I : Ideal Γ(X, ⊤))
    {x : Γ(X, ⊤)} (hx : x ∈ I) :
    (Scheme.IdealSheafData.ofIdealTop I).subschemeι.appTop x = 0 := by
  set 𝒦 := Scheme.IdealSheafData.ofIdealTop I
  set ι := 𝒦.subschemeι
  let U : X.affineOpens → 𝒦.subscheme.Opens := fun V ↦ ι ⁻¹ᵁ V.1
  have hcov : (⊤ : 𝒦.subscheme.Opens) ≤ iSup U := by
    intro t _
    obtain ⟨V, hV, htV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (ι.base t)) isOpen_univ
    obtain ⟨W, hW, rfl⟩ := hV
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW⟩, htV⟩
  refine 𝒦.subscheme.sheaf.eq_of_locally_eq' U ⊤ (fun V ↦ homOfLE le_top) hcov _ _ fun V ↦ ?_
  have hnat := congr($(ι.naturality (homOfLE (le_top : V.1 ≤ ⊤)).op) x)
  simp only [CommRingCat.comp_apply] at hnat
  change (𝒦.subscheme.presheaf.map (homOfLE le_top).op) (ι.app ⊤ x) =
    (𝒦.subscheme.presheaf.map (homOfLE le_top).op) 0
  rw [map_zero]
  have hmem : (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom x ∈ 𝒦.ideal V := by
    simp only [𝒦, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hmem
  exact hnat.symm.trans hmem

theorem isNilpotent_ker_of_isPullback {C : Type u} [CommRing C] {J : Ideal C}
    (hJ : IsNilpotent J) {X X₀ : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of C)) (g : X₀ ⟶ X)
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (C ⧸ J)))
    (h : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) :
    IsNilpotent g.ker := by
  obtain ⟨N, hN⟩ := hJ
  let ρ : C →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ f.appTop).hom
  let 𝒦 := Scheme.IdealSheafData.ofIdealTop (J.map ρ)
  let ι := 𝒦.subschemeι
  let β : C →+* Γ(𝒦.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ (ι ≫ f).appTop).hom
  have hβ : ∀ c ∈ J, β c = 0 := by
    intro c hc
    have : β c = ι.appTop (ρ c) := by
      simp only [β, ρ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [this]
    exact subschemeι_appTop_ofIdealTop_eq_zero _ (Ideal.mem_map_of_mem _ hc)
  let u : 𝒦.subscheme ⟶ Spec (CommRingCat.of (C ⧸ J)) :=
    (ι ≫ f).liftQuotient J fun c hc ↦ hβ c hc
  have hu : u ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = ι ≫ f :=
    Scheme.Hom.liftQuotient_comp _ _ _
  let k := h.lift ι u hu.symm
  have hk : k ≫ g = ι := h.lift_fst _ _ _
  have hle : g.ker ≤ 𝒦 := by
    have := Scheme.Hom.le_ker_comp k g
    rwa [hk, Scheme.IdealSheafData.ker_subschemeι] at this
  refine ⟨N, ?_⟩
  ext U : 2
  change g.ker.ideal U ^ N = (⊥ : Ideal Γ(X, U))
  refine le_bot_iff.mp ((Ideal.pow_right_mono (hle U) N).trans ?_)
  simp only [𝒦, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← Ideal.map_pow]
  rw [show J ^ N = ⊥ from hN, Ideal.map_bot]

lemma isClosedImmersion_of_isPullback_mk {C : Type u} [CommRing C] (J : Ideal C)
    {X X₀ : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of C)) (g : X₀ ⟶ X)
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (C ⧸ J)))
    (h : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) :
    IsClosedImmersion g :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip
    (IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of C) J)

theorem isAffineHom_of_isPullback_of_isNilpotent {C : Type u} [CommRing C] {J : Ideal C}
    (hJ : IsNilpotent J) {X Y Y₀ : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of C)) (q : Y ⟶ X)
    (j : Y₀ ⟶ Y) (p₀ : Y₀ ⟶ Spec (CommRingCat.of (C ⧸ J)))
    (h : IsPullback j p₀ (q ≫ s) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))
    [IsAffineHom (j ≫ q)] : IsAffineHom q := by
  constructor
  intro V hV
  let W := q ⁻¹ᵁ V
  have hres : IsPullback (j ∣_ W) ((j ⁻¹ᵁ W).ι ≫ p₀) (W.ι ≫ q ≫ s)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    (isPullback_morphismRestrict j W).paste_vert h
  have := isClosedImmersion_of_isPullback_mk J _ _ _ hres
  have : IsAffine (j ⁻¹ᵁ W) := hV.preimage (j ≫ q)
  exact isAffine_of_isClosedImmersion_of_isNilpotent_ker (j ∣_ W)
    (isNilpotent_ker_of_isPullback hJ _ _ _ hres)

theorem isFinite_of_isPullback_of_isNilpotent {C : Type} [CommRing C] {J : Ideal C}
    (hJ : IsNilpotent J) {X Z Y Y₀ : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of C)) [IsProper s]
    (i : Z ⟶ X) (s₀ : Z ⟶ Spec (CommRingCat.of (C ⧸ J)))
    (hi : IsPullback i s₀ s (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))
    (q : Y ⟶ X) [LocallyOfFiniteType q] (q₀ : Y₀ ⟶ Z) [IsFinite q₀] (j : Y₀ ⟶ Y)
    (hj : IsPullback j q₀ q i) : IsFinite q := by
  have hjs : IsPullback j (q₀ ≫ s₀) (q ≫ s)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := hj.paste_vert hi
  have := isClosedImmersion_of_isPullback_mk J _ _ _ hi
  have : IsAffineHom (j ≫ q) := by rw [hj.w]; infer_instance
  have := isAffineHom_of_isPullback_of_isNilpotent hJ s q j _ hjs
  have : IsProper s₀ := MorphismProperty.of_isPullback (P := @IsProper) hi inferInstance
  have hker : IsNilpotent (RingHom.ker (Ideal.Quotient.mk J)) := by rwa [Ideal.mk_ker]
  have : IsProper (q ≫ s) :=
    (isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective hker (q ≫ s) (q₀ ≫ s₀) j hjs).2.2.1
      inferInstance
  have : IsProper q := IsProper.of_comp q s
  have : IsIntegralHom q :=
    IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (f := q)).mpr ⟨inferInstance, inferInstance⟩

end WeilConjectures.P1Proper



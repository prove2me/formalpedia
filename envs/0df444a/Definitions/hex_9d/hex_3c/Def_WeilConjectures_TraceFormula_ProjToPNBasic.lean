-- Prove2me | Definitions.hex_9d.hex_3c.Def_WeilConjectures_TraceFormula_ProjToPNBasic
-- name    : WeilConjectures_TraceFormula_ProjToPNBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:41.556151+00:00
-- url     : https://prove2.me/theorems/9d3c8fe4-1eac-55cd-a233-64a462b5e909
-- title:
--   Standard charts of projective space
-- statement:
--   `DX i` is the standard chart where $X_i\neq0$; `rX i j` the section $X_j/X_i$ on it; `resX` restriction to $D(X_iX_k)$; with the basic facts on `Proj.awayι` and intersections of basic opens.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Standard charts of projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization Opposite

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

lemma appLE_congr_hom {X Y : Scheme} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

section General

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)

lemma le_awayι :
    (⊤ : (Spec (.of (Away 𝒜 f))).Opens) ≤ Proj.awayι 𝒜 f f_deg hm ⁻¹ᵁ Proj.basicOpen 𝒜 f := by
  rw [← Proj.opensRange_awayι 𝒜 f f_deg hm, Scheme.Hom.preimage_opensRange]

lemma awayι_appLE_awayToSection (x : Away 𝒜 f) :
    (Proj.awayι 𝒜 f f_deg hm).appLE (Proj.basicOpen 𝒜 f) ⊤ (le_awayι 𝒜 f_deg hm)
      (Proj.awayToSection 𝒜 f x) = (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv x := by
  have h := Proj.basicOpenToSpec_app_top 𝒜 f
  let U := Proj.basicOpen 𝒜 f
  let e := Proj.basicOpenIsoSpec 𝒜 f f_deg hm
  have he : e.hom = Proj.basicOpenToSpec 𝒜 f := rfl
  have h3 : e.hom.appTop ≫ e.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]
    rfl
  have hinj : Function.Injective e.hom.appTop := fun a b hab ↦ by
    have := congrArg e.inv.appTop hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h3] at this
  apply hinj
  have hg : e.hom ≫ Proj.awayι 𝒜 f f_deg hm = U.ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, e.hom_inv_id_assoc]
  have h5 := Scheme.Hom.appLE_comp_appLE e.hom (Proj.awayι 𝒜 f f_deg hm) U ⊤ ⊤
    (le_awayι 𝒜 f_deg hm) le_top
  have h6 : e.hom.appLE ⊤ ⊤ le_top = e.hom.appTop := rfl
  rw [h6] at h5
  rw [← ConcreteCategory.comp_apply, h5, appLE_congr_hom hg _ _ _ (by simp)]
  have h4 : (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv ≫ e.hom.appTop =
      Proj.awayToSection 𝒜 f ≫ U.topIso.inv := by
    rw [he, Scheme.Hom.appTop, h]
    simp
  rw [← ConcreteCategory.comp_apply _ e.hom.appTop, h4]
  simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv, ConcreteCategory.comp_apply]
  rfl

lemma injective_awayι_appLE :
    Function.Injective ((Proj.awayι 𝒜 f f_deg hm).appLE (Proj.basicOpen 𝒜 f) ⊤
      (le_awayι 𝒜 f_deg hm)) := by
  intro a b hab
  have hs := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway 𝒜 f f_deg hm).hom).2
  obtain ⟨a', rfl⟩ := hs a
  obtain ⟨b', rfl⟩ := hs b
  have e1 : (Proj.basicOpenIsoAway 𝒜 f f_deg hm).hom = Proj.awayToSection 𝒜 f := rfl
  rw [e1, awayι_appLE_awayToSection, awayι_appLE_awayToSection] at hab
  rw [(ConcreteCategory.bijective_of_isIso _).1 hab]

include hm in

lemma basicOpen_inf_eq {g : A} {m' : ℕ} (g_deg : g ∈ 𝒜 m') (hm' : 0 < m') :
    Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g =
      (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem f_deg g_deg)) := by
  let ι := Proj.awayι 𝒜 f f_deg hm
  have h1 : ι ⁻¹ᵁ (Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g) =
      ι ⁻¹ᵁ (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem f_deg g_deg)) := by
    have hb := Scheme.basicOpen_appLE ι ⊤ (Proj.basicOpen 𝒜 f) (le_awayι 𝒜 f_deg hm)
      (Proj.awayToSection 𝒜 f (Away.isLocalizationElem f_deg g_deg))
    rw [awayι_appLE_awayToSection, basicOpen_eq_of_affine, top_inf_eq] at hb
    rw [← hb, Scheme.Hom.preimage_inf, ← Proj.awayι_preimage_basicOpen 𝒜 f_deg hm g_deg hm',
      show ι ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤ from top_le_iff.1 (le_awayι 𝒜 f_deg hm), top_inf_eq]
  have hle : (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem f_deg g_deg)) ≤
      ι.opensRange := by
    rw [Proj.opensRange_awayι]
    exact Scheme.basicOpen_le _ _
  have hle' : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ ι.opensRange := by
    rw [Proj.opensRange_awayι]
    exact inf_le_left
  rw [← inf_eq_right.2 hle, ← inf_eq_right.2 hle', ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← Scheme.Hom.image_preimage_eq_opensRange_inf, h1]

end General

section PS

variable (R : Type) [CommRing R] (M : ℕ)

/-- The standard chart of projective space where `X i` does not vanish. -/
abbrev DX (i : Fin (M + 1)) : (PS R M).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) (X i)

/-- The section `X j / X i` on the chart `DX R M i`. -/
abbrev rX (i j : Fin (M + 1)) : Γ(PS R M, DX R M i) :=
  Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) (X i)
    (ProjSpace.ratio R M i j)

variable {R M}

lemma rX_self (i : Fin (M + 1)) : rX R M i i = 1 := by
  rw [rX, ProjSpace.ratio_self, map_one]

lemma ratio_eq_isLocalizationElem (i j : Fin (M + 1)) :
    ProjSpace.ratio R M i j = Away.isLocalizationElem (ProjSpace.X_mem_one R M i)
      (ProjSpace.X_mem_one R M j) := by
  apply HomogeneousLocalization.val_injective
  simp [ProjSpace.ratio, Away.val_mk]

lemma DX_inf (i j : Fin (M + 1)) : DX R M i ⊓ DX R M j = (PS R M).basicOpen (rX R M i j) := by
  rw [rX, ratio_eq_isLocalizationElem]
  exact basicOpen_inf_eq _ (ProjSpace.X_mem_one R M i) one_pos (ProjSpace.X_mem_one R M j) one_pos

omit [CommRing R] in
lemma val_awayMap_ratio' [CommRing R] (i i' : Fin (M + 1)) {f g : MvPolynomial (Fin (M + 1)) R}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R 1) (hx : X i * X i' = f * g)
    (r : Away (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) f) (a : MvPolynomial (Fin (M + 1)) R)
    (hr : r.val = Localization.mk a (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)) :
    (awayMap _ hg hx r).val = Localization.mk (a * g)
      (⟨(X i * X i' : MvPolynomial (Fin (M + 1)) R) ^ 1, ⟨1, rfl⟩⟩ :
        Submonoid.powers (X i * X i' : MvPolynomial (Fin (M + 1)) R)) := by
  rw [val_awayMap, hr]
  have hv : algebraMap (MvPolynomial (Fin (M + 1)) R)
      (Localization.Away (X i * X i' : MvPolynomial (Fin (M + 1)) R)) f
      * Localization.mk g (⟨(X i * X i' : MvPolynomial (Fin (M + 1)) R) ^ 1, ⟨1, rfl⟩⟩ :
        Submonoid.powers (X i * X i' : MvPolynomial (Fin (M + 1)) R)) = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [hx]⟩
  rw [Localization.awayLift_mk (hv := hv), ← Localization.mk_one_eq_algebraMap, pow_one,
    Localization.mk_mul, one_mul]

lemma awayMap_ratio_mul (i k j : Fin (M + 1)) :
    awayMap _ (ProjSpace.X_mem_one R M k) rfl (ProjSpace.ratio R M i j) =
      awayMap _ (ProjSpace.X_mem_one R M k) rfl (ProjSpace.ratio R M i k) *
        awayMap _ (ProjSpace.X_mem_one R M i)
          (mul_comm (X i) (X k) : (X i * X k : MvPolynomial (Fin (M + 1)) R) = X k * X i)
          (ProjSpace.ratio R M k j) := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul,
    val_awayMap_ratio' i k (ProjSpace.X_mem_one R M k) rfl _ (X j)
      (by rw [ProjSpace.ratio, Away.val_mk]),
    val_awayMap_ratio' i k (ProjSpace.X_mem_one R M k) rfl _ (X k)
      (by rw [ProjSpace.ratio, Away.val_mk]),
    val_awayMap_ratio' i k (ProjSpace.X_mem_one R M i) (mul_comm (X i) (X k)) _ (X j)
      (by rw [ProjSpace.ratio, Away.val_mk]),
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- Restriction from `DX R M i` to the basic open of `X i * X k`. -/
abbrev resX (i k : Fin (M + 1)) :
    Γ(PS R M, DX R M i) ⟶ Γ(PS R M, Proj.basicOpen (MvPolynomial.homogeneousSubmodule
      (Fin (M + 1)) R) (X i * X k)) :=
  (PS R M).presheaf.map (homOfLE (Proj.basicOpen_mono _ _ _ ⟨X k, rfl⟩)).op

lemma resX_awayToSection (i k : Fin (M + 1)) (x) :
    resX i k (Proj.awayToSection _ (X i) x) =
      Proj.awayToSection _ (X i * X k) (awayMap _ (ProjSpace.X_mem_one R M k) rfl x) := by
  have := Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
    (f := X i) (ProjSpace.X_mem_one R M k) (x := X i * X k) rfl
  exact (ConcreteCategory.congr_hom this x).symm

lemma rX_mul (i k j : Fin (M + 1)) :
    resX i k (rX R M i j) = resX i k (rX R M i k) *
      (PS R M).presheaf.map (homOfLE (Proj.basicOpen_mono _ _ _
        ⟨X i, (mul_comm (X i) (X k) : (X i * X k : MvPolynomial (Fin (M + 1)) R) = X k * X i)⟩)).op
        (rX R M k j) := by
  have h3 := Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
    (f := X k) (ProjSpace.X_mem_one R M i) (x := X i * X k) (mul_comm (X i) (X k))
  have h3' : (PS R M).presheaf.map (homOfLE (Proj.basicOpen_mono _ _ _
      ⟨X i, (mul_comm (X i) (X k) : (X i * X k : MvPolynomial (Fin (M + 1)) R) = X k * X i)⟩)).op
        (Proj.awayToSection _ (X k) (ProjSpace.ratio R M k j)) =
      Proj.awayToSection _ (X i * X k) (awayMap _ (ProjSpace.X_mem_one R M i)
        (mul_comm (X i) (X k)) (ProjSpace.ratio R M k j)) := by
    rw [← ConcreteCategory.comp_apply, ← h3]
    rfl
  rw [rX, rX, rX, resX_awayToSection, resX_awayToSection, h3', awayMap_ratio_mul, map_mul]

lemma awayToSection_algebraMap (i : Fin (M + 1)) (r : R) :
    Proj.awayToSection _ (X i) (algebraMap R (Away (MvPolynomial.homogeneousSubmodule
      (Fin (M + 1)) R) (X i)) r) =
      (ProjSpace.π R M).appLE ⊤ (DX R M i) le_top ((Scheme.ΓSpecIso (.of R)).inv r) := by
  apply injective_awayι_appLE _ (ProjSpace.X_mem_one R M i) one_pos
  rw [awayι_appLE_awayToSection, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE, appLE_congr_hom (ProjSpace.awayι_comp_π R M i) _ _ _ le_top]
  change _ = (Spec.map _).appTop _
  rw [← ConcreteCategory.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

end PS

end WeilConjectures.TraceFormula.Proj



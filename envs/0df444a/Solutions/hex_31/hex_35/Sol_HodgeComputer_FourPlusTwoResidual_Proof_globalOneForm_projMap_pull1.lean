-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap_pull1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:41:17.110449+00:00
-- url     : https://prove2.me/submissions/669dec93-b4d0-4b03-9281-3a6ff244e3e1

import Definitions.hex_6f.hex_8b.Def_HodgeComputerFPT_GlobalOneForm_ProjMap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section ProjMapPull1Proof

private lemma appLE_congr_hom {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

private lemma awayToSection_comp_awayι_appLE {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (k : Fin 4) :
    letI := CyclicGradRing.gradedRing hH
    let 𝒜 := CyclicGradRing.grade K H
    let hle : ⊤ ≤ Proj.awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one ⁻¹ᵁ
        Proj.basicOpen 𝒜 (Z_hom H k.castSucc) := fun y _ => by
      rw [← Proj.opensRange_awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one]
      exact ⟨y, rfl⟩
    Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫
      (Proj.awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one).appLE
        (Proj.basicOpen 𝒜 (Z_hom H k.castSucc)) ⊤ hle ≫
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom =
      𝟙 _ := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only
  let 𝒜 := CyclicGradRing.grade K H
  let U := Proj.basicOpen 𝒜 (Z_hom H k.castSucc)
  let iso := Proj.basicOpenIsoSpec 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one
  have hle : ⊤ ≤ Proj.awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one ⁻¹ᵁ U := fun y _ => by
    change (Proj.awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one).base y ∈
      Proj.basicOpen 𝒜 (Z_hom H k.castSucc)
    rw [← Proj.opensRange_awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one]
    exact ⟨y, rfl⟩
  have h1 : (Proj.awayι 𝒜 (Z_hom H k.castSucc) (Z_hom_mem_one H k) Nat.zero_lt_one).appLE U ⊤ hle =
      U.topIso.inv ≫ iso.inv.appTop := by
    rw [appLE_congr_hom (Proj.basicOpenIsoSpec_inv_ι 𝒜 (Z_hom H k.castSucc)
        (Z_hom_mem_one H k) Nat.zero_lt_one).symm U ⊤ hle,
      ← Scheme.Hom.appLE_comp_appLE (f := iso.inv) (g := U.ι) (U := U) (V := ⊤) (W := ⊤)
        (e₁ := fun y _ => y.2) (e₂ := fun _ _ => trivial)]
    congr 1
  rw [h1]
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom ≫
      Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫ U.topIso.inv = iso.hom.appTop := by
    rw [Proj.basicOpenIsoSpec_hom, ← Proj.basicOpenToSpec_app_top 𝒜 (Z_hom H k.castSucc)]
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom ≫
      (Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫ U.topIso.inv ≫ iso.inv.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom ≫ 𝟙 _ := by
    calc (Scheme.ΓSpecIso _).hom ≫
            (Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫ U.topIso.inv ≫ iso.inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        = ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫ U.topIso.inv) ≫
            iso.inv.appTop ≫ (Scheme.ΓSpecIso _).hom := by simp only [Category.assoc]
      _ = iso.hom.appTop ≫ iso.inv.appTop ≫ (Scheme.ΓSpecIso _).hom := by rw [h2]
      _ = (iso.inv ≫ iso.hom).appTop ≫ (Scheme.ΓSpecIso _).hom := by
            rw [← Category.assoc, ← Scheme.Hom.comp_appTop]
      _ = (Scheme.ΓSpecIso _).hom ≫ 𝟙 _ := by
            rw [Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp, Category.comp_id]
  exact (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of
    (HomogeneousLocalization.Away 𝒜 (Z_hom H k.castSucc)))).hom).mp h3

theorem secEquiv1_pullback_secOf {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    letI := CyclicGradRing.gradedRing hH
    G.secEquiv1 (HodgeComputer.CechDeRham.secPullback (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (secOf hH 1 le_rfl f hf)) = evalCyclic H z₁ hz₁ f := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  let ι := projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01
  have hImg1 : G.glueData.ι true ''ᵁ ⊤ = G.U₁ := by
    apply Opens.ext; ext y; simp [GlueTwoAffineData.U₁, Scheme.Hom.opensRange]
  unfold GlueTwoAffineData.secEquiv1
  rw [GlueTwoAffineData.secEquivOfOpenImmersion_apply _ _ _ _ hImg1]
  have hle_top : ⊤ ≤ (G.glueData.ι true ≫ ι) ⁻¹ᵁ Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc) :=
    fun y _ => U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ⟨y, rfl⟩
  have hnat : Proj.awayToSection 𝒜 (Z_hom H (1 : Fin 4).castSucc) ≫
      (THScheme hH).presheaf.map (homOfLE (le_refl (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)))).op ≫
      ι.appLE (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) G.U₁
        (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) ≫
      G.scheme.presheaf.map (eqToHom hImg1).op ≫
      (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom =
      CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1) := by
    have hmap_id : (THScheme hH).presheaf.map (homOfLE (le_refl (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)))).op = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hmap_id, Category.id_comp]
    have hcomp1 : ι.appLE (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) G.U₁
          (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) ≫
        G.scheme.presheaf.map (eqToHom hImg1).op ≫
        (G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge =
        (G.glueData.ι true ≫ ι).appLE (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) ⊤ hle_top := by
      rw [Subsingleton.elim (eqToHom hImg1) (homOfLE hImg1.le), ← Category.assoc,
        Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
    rw [← Category.assoc (G.scheme.presheaf.map (eqToHom hImg1).op),
      ← Category.assoc (ι.appLE _ _ _), hcomp1]
    have hfac := ι_true_comp_projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01
    have hle_aw : ⊤ ≤ Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one ⁻¹ᵁ
        Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc) := fun y _ => by
      change (Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one).base y ∈
        Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)
      rw [← Proj.opensRange_awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one]
      exact ⟨y, rfl⟩
    have hcomp2 : (G.glueData.ι true ≫ ι).appLE (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) ⊤ hle_top =
        (Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one).appLE
          (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) ⊤ hle_aw ≫
        (Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1))).appTop := by
      rw [appLE_congr_hom hfac,
        ← Scheme.Hom.appLE_comp_appLE (f := Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1)))
          (g := Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one)
          (U := Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) (V := ⊤) (W := ⊤)
          (e₁ := hle_aw) (e₂ := fun _ _ => trivial)]
      rfl
    rw [hcomp2, Category.assoc, Scheme.ΓSpecIso_naturality,
      ← Category.assoc ((Proj.awayι 𝒜 (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one).appLE _ _ _),
      ← Category.assoc (Proj.awayToSection 𝒜 (Z_hom H (1 : Fin 4).castSucc)),
      awayToSection_comp_awayι_appLE hH 1, Category.id_comp]
  have happ := congrArg (fun φ => φ.hom (HomogeneousLocalization.Away.mk 𝒜 (Z_hom_mem_one H 1) d f
    (by rw [smul_eq_mul, mul_one]; exact hf))) hnat
  change (Scheme.ΓSpecIso (CommRingCat.of G.B₁)).hom.hom
    (((G.glueData.ι true).appLE (G.glueData.ι true ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (G.glueData.ι true) ⊤).ge).hom
      ((G.scheme.presheaf.map (eqToHom hImg1).op).hom
        ((ι.appLE (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)) G.U₁
            (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)).hom
          (((THScheme hH).presheaf.map (homOfLE (le_refl (Proj.basicOpen 𝒜 (Z_hom H (1 : Fin 4).castSucc)))).op).hom
            ((Proj.awayToSection 𝒜 (Z_hom H (1 : Fin 4).castSucc)).hom
              (HomogeneousLocalization.Away.mk 𝒜 (Z_hom_mem_one H 1) d f
                (by rw [smul_eq_mul, mul_one]; exact hf))))))) =
    evalCyclic H z₁ hz₁ f
  rw [← awayEvalHom_mk hH 1 z₁ hz₁ hz1_1 f hf]
  exact happ

private theorem projMapPull1Bundle_proof : ProjMapPull1Bundle where
  secEquiv1_pullback_secOf := @secEquiv1_pullback_secOf

end ProjMapPull1Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.ProjMapPull1Bundle :=
  FptGlobalOneForm.projMapPull1Bundle_proof

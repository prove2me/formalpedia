-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:52:27.306163+00:00
-- url     : https://prove2.me/submissions/1204ac42-ea9c-4e13-b981-3d5a9646ff81

import Definitions.hex_e1.hex_a3.Def_HodgeComputerFPT_PurityGlobal_GysinDef
import Definitions.hex_b1.hex_64.Def_HodgeComputerFPT_PurityGlobal_ExtAux
import Theorems.hex_fd.hex_c5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_extAux

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

private lemma H_dR_support_to_H_dR_iso {K' : Type} [CommRing K'] {X₁ X₂ U₁ U₂ : Scheme.{0}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K')} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX₁ hU₁ n
        (H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z) =
      H_dR_pullback heX hX₁ hX₂ n (H_dR_support_to_H_dR hj₂ hX₂ hU₂ n z) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extAux).H_dR_support_to_H_dR_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z

private lemma H_dR_support_to_H_dR_iso_refl {K' : Type} [CommRing K'] {X U₁ U₂ : Scheme.{0}}
    [X.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X} {j₂ : U₂ ⟶ X} (hj₁ : j₁ ≫ sX = sU₁) (hj₂ : j₂ ≫ sX = sU₂)
    (eU : U₁ ≅ U₂) (heU : eU.hom ≫ sU₂ = sU₁) (hsq : eU.hom ≫ j₂ = j₁ ≫ (Iso.refl X).hom)
    (hX : Nonempty (FinAffineCover X)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX hU₁ n
        (H_dR_support_iso hj₁ hj₂ (Iso.refl X) eU (Category.id_comp _) heU hsq hX hX hU₁ hU₂ n z) =
      H_dR_support_to_H_dR hj₂ hX hU₂ n z :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extAux).H_dR_support_to_H_dR_iso_refl hj₁ hj₂ eU heU hsq hX hU₁ hU₂ n z

private lemma H_dR_support_to_H_dR_restrict_iso_refl {K' : Type} [CommRing K'] {X U W : Scheme.{0}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sU : U ⟶ Spec (CommRingCat.of K')}
    {sW : W ⟶ Spec (CommRingCat.of K')}
    {jU : U ⟶ X} {jW : W ⟶ U} {jXW : W ⟶ X}
    (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW) (hjXW : jXW ≫ sX = sW)
    (hsq : (Iso.refl W).hom ≫ jXW = (jW ≫ jU) ≫ (Iso.refl X).hom)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hbij : Function.Bijective (H_dR_support_restrict hjU hjW hX hU hW n))
    (z : H_dR_support hjXW hX hW n) :
    H_dR_support_to_H_dR hjW hU hW n
        (((H_dR_support_iso (by rw [Category.assoc, hjU, hjW]) hjXW
            (Iso.refl X) (Iso.refl W) (Category.id_comp _) (Category.id_comp _)
            hsq hX hX hW hW n).trans
          (LinearEquiv.ofBijective (H_dR_support_restrict hjU hjW hX hU hW n) hbij)) z) =
      H_dR_pullback hjU hU hX n (H_dR_support_to_H_dR hjXW hX hW n z) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extAux).H_dR_support_to_H_dR_restrict_iso_refl hjU hjW hjXW hsq hX hU hW n hbij z

private lemma H_dR_support_to_H_dR_excision {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :
    H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
        (H_dR_support_excision sX hUV hX hU hV hUVcov n z) =
      H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
        (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n z) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extAux).H_dR_support_to_H_dR_excision sX hUV hX hU hV hUVcov n z

theorem globalGysinClass_restrict_U1
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM' := by
  set z := globalGysinSupportClass hTK_purity
  let w : H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 :=
    globalSupportIso1 (globalSupportIso0 hTK_purity z)
  have hz_eq : globalSupportIso3 gysinClassM' = globalSupportIso2 w := by
    have h1 := (globalGysinSupportEquiv hTK_purity).apply_symm_apply gysinClassM'
    change globalSupportIso3.symm (globalSupportIso2 w) = gysinClassM' at h1
    exact (congrArg globalSupportIso3 h1).symm.trans (globalSupportIso3.apply_symm_apply _)
  have hto := congrArg (H_dR_support_to_H_dR
    (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
    (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    hVY_cov hUVY_cov 4) hz_eq
  have hLHS : H_dR_support_to_H_dR
        (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 (globalSupportIso3 gysinClassM') =
      H_dR_pullback (f := eV_Y.hom) (sY := sU1xTK)
        (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
        hVY_cov hU1xTK_cov 4 (H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM') :=
    H_dR_support_to_H_dR_iso
      (sX₁ := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sX₂ := sU1xTK)
      (sU₁ := (U_Y ⊓ V_Y).ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := sWM')
      (j₁ := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y)) (j₂ := WM'_open.ι)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) sWM'_eq
      eV_Y eUV_Y
      (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
      (by
        rw [sWM', sU1xTK]
        simpa only [Category.assoc] using congrArg (· ≫ sCxTK) eUV_Y_hom_fac)
      eUV_Y_hom_sq hVY_cov hU1xTK_cov hUVY_cov hWM'_cov 4 gysinClassM'
  have hRHS2 : H_dR_support_to_H_dR
        (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 (globalSupportIso2 w) =
      H_dR_pullback (f := V_Y.ι) (sY := Y'_open.ι ≫ sCxTK) rfl hVY_cov hY'_cov 4
        (H_dR_support_to_H_dR (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 w) := by
    unfold globalSupportIso2
    exact H_dR_support_to_H_dR_excision (Y'_open.ι ≫ sCxTK) U_Y_sup_V_Y hY'_cov hUY_cov hVY_cov hUVY_cov 4 w
  have hRHS1 : H_dR_support_to_H_dR (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 w =
      H_dR_support_to_H_dR (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4
        (globalSupportIso0 hTK_purity z) := by
    exact H_dR_support_to_H_dR_iso_refl
      (sX := Y'_open.ι ≫ sCxTK)
      (sU₁ := U_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
      (j₁ := U_Y.ι) (j₂ := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eW_Y (by rw [← Category.assoc, eW_Y_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact eW_Y_hom_homOfLE)
      hY'_cov hUY_cov hWZ'_cov 4 (globalSupportIso0 hTK_purity z)
  have hRHS0 : H_dR_support_to_H_dR (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
        (sX := Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4
        (globalSupportIso0 hTK_purity z) =
      H_dR_pullback (f := Y'_open.ι) (sY := sCxTK) rfl hY'_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) := by
    exact H_dR_support_to_H_dR_restrict_iso_refl
      (sX := sCxTK) (sU := Y'_open.ι ≫ sCxTK) (sW := W_Z'_open.ι ≫ sCxTK)
      (jU := Y'_open.ι) (jW := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (jXW := W_Z'_open.ι)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
      (by simp [Scheme.homOfLE_ι]) hCxTK_cov hY'_cov hWZ'_cov 4 _ z
  have hstep1 := hLHS.symm.trans (hto.trans (hRHS2.trans
    (congrArg (H_dR_pullback (f := V_Y.ι) (sY := Y'_open.ι ≫ sCxTK) rfl hVY_cov hY'_cov 4)
      (hRHS1.trans hRHS0))))
  have hcomp_R : H_dR_pullback (f := V_Y.ι) (sY := Y'_open.ι ≫ sCxTK) rfl hVY_cov hY'_cov 4
        (H_dR_pullback (f := Y'_open.ι) (sY := sCxTK) rfl hY'_cov hCxTK_cov 4
          (globalGysinClass hTK_purity)) =
      H_dR_pullback (f := eV_Y.hom) (sY := sU1xTK)
        (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc]) hVY_cov hU1xTK_cov 4
        (H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
          (globalGysinClass hTK_purity)) := by
    have h1 := LinearMap.congr_fun
      (H_dR_pullback_comp (f := V_Y.ι) (g := Y'_open.ι)
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := Y'_open.ι ≫ sCxTK) (sZ := sCxTK)
        rfl rfl hVY_cov hY'_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    have h2 := LinearMap.congr_fun
      (H_dR_pullback_comp (f := eV_Y.hom) (g := U1_x_TK_open.ι)
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := sU1xTK) (sZ := sCxTK)
        (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
        sU1xTK_eq
        hVY_cov hU1xTK_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    have h3 := LinearMap.congr_fun
      (H_dR_pullback_congr (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := sCxTK)
        eV_Y_hom_fac.symm (by rw [Category.assoc]) (by rw [eV_Y_hom_fac, Category.assoc])
        hVY_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    exact h1.symm.trans (h3.trans h2)
  exact (H_dR_pullback_iso_injective eV_Y
    (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc]) hVY_cov hU1xTK_cov 4
    (hstep1.trans hcomp_R)).symm

/-- Corollary: pulling `globalGysinClass hTK_purity` back to `U₁ ×_K T_K` equals the explicit
20-open cocycle class `gysinDataU1xTK.cocycle` (`gysinClassM'_to_H_dR`)! -/
theorem globalGysinClass_restrict_U1_eq_cocycle
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_equiv sU1xTK hU1xTK_cov cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
  (globalGysinClass_restrict_U1 hTK_purity).trans gysinClassM'_to_H_dR

/-- Pulling `globalGysinClass hTK_purity` back to the off-graph open `C ×_K A₀` vanishes! -/
theorem globalGysinClass_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) = 0 := by
  have hfac : C_x_TK.homOfLE A0_le_W_Z'_open ≫ W_Z'_open.ι = (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι :=
    Scheme.homOfLE_ι C_x_TK A0_le_W_Z'_open
  have heq := LinearMap.congr_fun
    (H_dR_pullback_congr hfac.symm rfl (by rw [Category.assoc, ← Category.assoc, Scheme.homOfLE_ι])
      hCxA0_cov hCxTK_cov 4)
    (globalGysinClass hTK_purity)
  rw [heq, H_dR_pullback_comp (hf := (by rw [← Category.assoc, Scheme.homOfLE_ι])) (hg := rfl)
    hCxA0_cov hWZ'_cov hCxTK_cov 4]
  simp only [LinearMap.comp_apply, globalGysinClass,
    H_dR_pullback_support_to_H_dR, map_zero]

theorem prodIdMap_pullback_restrict_A0_eq_zero (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK)
    (hA0 : A0_open ≤ f ⁻¹ᵁ A0_open) (n : ℤ) (α : H_dR sCxTK hCxTK_cov n)
    (hα : H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n α = 0) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n
        (H_dR_pullback (prodIdMap_comp_sCxTK f hf) hCxTK_cov hCxTK_cov n α) = 0 := by
  let A0_pb : C_x_TK.Opens := prodDataCxTK.π₂ ⁻¹ᵁ A0_open
  have hrange : Set.range ((A0_pb.ι ≫ prodIdMap f hf).base) ⊆ Set.range A0_pb.ι.base := by
    rintro _ ⟨x, rfl⟩
    have hxA0 : prodDataCxTK.π₂ (A0_pb.ι x) ∈ A0_open := x.2
    have hfx : prodDataCxTK.π₂ (prodIdMap f hf (A0_pb.ι x)) ∈ A0_open := by
      rw [← Scheme.Hom.comp_apply, prodIdMap_comp_π₂, Scheme.Hom.comp_apply]
      exact hA0 hxA0
    exact ⟨⟨prodIdMap f hf (A0_pb.ι x), hfx⟩, rfl⟩
  let f_lift : A0_pb.toScheme ⟶ A0_pb.toScheme :=
    IsOpenImmersion.lift A0_pb.ι (A0_pb.ι ≫ prodIdMap f hf) hrange
  have hf_lift_fac : f_lift ≫ A0_pb.ι = A0_pb.ι ≫ prodIdMap f hf :=
    IsOpenImmersion.lift_fac _ _ _
  have hf_lift_s : f_lift ≫ (A0_pb.ι ≫ sCxTK) = A0_pb.ι ≫ sCxTK := by
    rw [← Category.assoc, hf_lift_fac, Category.assoc, prodIdMap_comp_sCxTK]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  have hcongr := LinearMap.congr_fun
    (H_dR_pullback_congr (sX := A0_pb.ι ≫ sCxTK) (sY := sCxTK) hf_lift_fac.symm
      (by rw [Category.assoc, prodIdMap_comp_sCxTK])
      (by rw [Category.assoc, hf_lift_s])
      hCxA0_cov hCxTK_cov n) α
  rw [hcongr, H_dR_pullback_comp hf_lift_s rfl hCxA0_cov hCxA0_cov hCxTK_cov n,
    LinearMap.comp_apply, hα, map_zero]

theorem globalGysinClass_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q))
    (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK)
    (hωA0 : ω_T ⁻¹ᵁ A0_open = A0_open) (hσA0 : σ_T ⁻¹ᵁ A0_open = A0_open) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj ω_T σ_T hω hσ 4 (globalGysinClass hTK_purity)) = 0 := by
  have hω_le : A0_open ≤ ω_T ⁻¹ᵁ A0_open := hωA0.symm.le
  have hσ_le : A0_open ≤ σ_T ⁻¹ᵁ A0_open := hσA0.symm.le
  have hω2_le : A0_open ≤ (ω_T ≫ ω_T) ⁻¹ᵁ A0_open := by
    rw [Scheme.Hom.comp_preimage, hωA0, hωA0]
  let resA0 := H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
  let α := globalGysinClass hTK_purity
  let pω := H_dR_pullback (prodIdMap_comp_sCxTK ω_T hω) hCxTK_cov hCxTK_cov 4
  let pω2 := H_dR_pullback (prodIdMap_comp_sCxTK (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]))
    hCxTK_cov hCxTK_cov 4
  let pσ := H_dR_pullback (prodIdMap_comp_sCxTK σ_T hσ) hCxTK_cov hCxTK_cov 4
  have h0 : resA0 α = 0 := globalGysinClass_restrict_A0 hTK_purity
  have hpω : resA0 (pω α) = 0 := prodIdMap_pullback_restrict_A0_eq_zero ω_T hω hω_le 4 α h0
  have hpω2 : resA0 (pω2 α) = 0 :=
    prodIdMap_pullback_restrict_A0_eq_zero (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]) hω2_le 4 α h0
  let β := (3 : K)⁻¹ • (α + (zeta3K ^ 2) • pω α + zeta3K • pω2 α)
  have hβ : resA0 β = 0 := by
    dsimp only [β]
    rw [map_smul, map_add, map_add, map_smul, map_smul, h0, hpω, hpω2,
      smul_zero, smul_zero, add_zero, add_zero, smul_zero]
  have hpσ : resA0 (pσ β) = 0 := prodIdMap_pullback_restrict_A0_eq_zero σ_T hσ hσ_le 4 β hβ
  have hbi : biEigenProj ω_T σ_T hω hσ 4 α = (2 : K)⁻¹ • (β - pσ β) := by
    dsimp only [biEigenProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, β, pω, pω2, pσ, α]
  change resA0 (biEigenProj ω_T σ_T hω hσ 4 α) = 0
  rw [hbi, map_smul, map_sub, hβ, hpσ, sub_zero, smul_zero]

/-- **Concrete `(omegaTK, sigmaTK)` Bi-Eigenprojection Vanishing on `C ×_K A₀`!** -/
theorem globalGysinClass_omegaSigma_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4
          (globalGysinClass hTK_purity)) = 0 :=
  globalGysinClass_biEigen_restrict_A0 hTK_purity omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK
    omegaTK_preimage_A_0 sigmaTK_preimage_A_0

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalExtBundle where
  globalGysinClass_restrict_U1 := FptPurityGlobal.globalGysinClass_restrict_U1
  globalGysinClass_restrict_U1_eq_cocycle := FptPurityGlobal.globalGysinClass_restrict_U1_eq_cocycle
  globalGysinClass_restrict_A0 := FptPurityGlobal.globalGysinClass_restrict_A0
  prodIdMap_pullback_restrict_A0_eq_zero := FptPurityGlobal.prodIdMap_pullback_restrict_A0_eq_zero
  globalGysinClass_biEigen_restrict_A0 := FptPurityGlobal.globalGysinClass_biEigen_restrict_A0
  globalGysinClass_omegaSigma_biEigen_restrict_A0 := FptPurityGlobal.globalGysinClass_omegaSigma_biEigen_restrict_A0

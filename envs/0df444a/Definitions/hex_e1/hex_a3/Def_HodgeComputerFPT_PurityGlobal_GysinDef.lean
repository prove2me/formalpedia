-- Prove2me | Definitions.hex_e1.hex_a3.Def_HodgeComputerFPT_PurityGlobal_GysinDef
-- name    : HodgeComputerFPT_PurityGlobal_GysinDef
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:49:50.210163+00:00
-- url     : https://prove2.me/theorems/e1a3b96d-4ff7-5666-a8bd-90bbbc29dede
-- title:
--   PurityGlobal GysinDef: Global Gysin Class, `prodIdMap`, `biEigenProj`, and `Ext` Bundle
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_GysinDef` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_02.hex_d4.Def_HodgeComputerFPT_PurityGlobal_Core
import Theorems.hex_8f.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveMain
import Theorems.hex_b7.hex_3e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_openGeomMain

/-!
# PurityGlobal GysinDef: Global Gysin Class, `prodIdMap`, `biEigenProj`, and `Ext` Bundle
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

theorem curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveMain).curveC_H0_restrict_bijective

theorem curveC_H1_restrict_injective :
    Function.Injective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveMain).curveC_H1_restrict_injective

theorem curveC_support_vanish_below_two :
    ∀ p : ℤ, p < 2 →
      Subsingleton (H_dR_support (j := curveU1.ι) (sX := sC) rfl ⟨curveCover2⟩ ⟨curveU1Cover1⟩ p) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveMain).curveC_support_vanish_below_two

theorem W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomMain).W_Z'_open_inf_U1

theorem W_Z'_open_sup_U1 : W_Z'_open ⊔ U1_x_TK_open = Y'_open :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomMain).W_Z'_open_sup_U1

theorem hWZ'_cov : Nonempty (FinAffineCover W_Z'_open.toScheme) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomMain).hWZ'_cov

abbrev coverPullbackIso {A B : Scheme.{0}} (e : A ≅ B) (CovB : FinAffineCover B) :
    FinAffineCover A where
  m := CovB.m
  open_ i := e.hom ⁻¹ᵁ CovB.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact CovB.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ CovB.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, CovB.open_ i := by rw [CovB.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-! ### 3.2: Product Support Vanishing and Global Gysin Extension -/

/-- Product support vanishing on `C ×_K T_K \ Y'_open` below degree `6 = 2 + 4`, parameterized
by 3-fold purity `hTK_purity` on `T_K \ U_{FG}` below degree `4`. -/
theorem Y'_support_vanish_below_six
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    ∀ n : ℤ, n < 6 →
      Subsingleton (H_dR_support (j := Y'_open.ι) (sX := sCxTK) rfl hCxTK_cov hY'_cov n) :=
  H_dR_support_vanish_prod prodDataCxTK curveU1 U_FG_open
    ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov ⟨curveU1Cover1⟩ hU_FG_cov hY'_cov 2 4
    curveC_support_vanish_below_two hTK_purity

def U_Y : Y'_open.toScheme.Opens := Y'_open.ι ⁻¹ᵁ W_Z'_open

def V_Y : Y'_open.toScheme.Opens := Y'_open.ι ⁻¹ᵁ U1_x_TK_open

lemma U_Y_sup_V_Y : U_Y ⊔ V_Y = ⊤ := by
  apply Opens.ext; ext x
  change x.1 ∈ W_Z'_open ∨ x.1 ∈ U1_x_TK_open ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hx : x.1 ∈ W_Z'_open ⊔ U1_x_TK_open := by rw [W_Z'_open_sup_U1]; exact x.2
  exact hx

def eW_Y : U_Y.toScheme ≅ W_Z'_open.toScheme :=
  IsOpenImmersion.isoOfRangeEq (U_Y.ι ≫ Y'_open.ι) W_Z'_open.ι (by
    have hrange : (U_Y.ι ≫ Y'_open.ι).opensRange = W_Z'_open.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, U_Y,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr W_Z'_open_le_Y'_open]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma eW_Y_hom_fac : eW_Y.hom ≫ W_Z'_open.ι = U_Y.ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma eW_Y_hom_homOfLE : eW_Y.hom ≫ C_x_TK.homOfLE W_Z'_open_le_Y'_open = U_Y.ι := by
  rw [← cancel_mono Y'_open.ι, Category.assoc, Scheme.homOfLE_ι, eW_Y_hom_fac]

def eV_Y : V_Y.toScheme ≅ U1_x_TK :=
  IsOpenImmersion.isoOfRangeEq (V_Y.ι ≫ Y'_open.ι) U1_x_TK_open.ι (by
    have hrange : (V_Y.ι ≫ Y'_open.ι).opensRange = U1_x_TK_open.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, V_Y,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr U1_x_TK_open_le_Y'_open]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma eV_Y_hom_fac : eV_Y.hom ≫ U1_x_TK_open.ι = V_Y.ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def eUV_Y : (U_Y ⊓ V_Y).toScheme ≅ WM' :=
  IsOpenImmersion.isoOfRangeEq ((U_Y ⊓ V_Y).ι ≫ Y'_open.ι) (WM'_open.ι ≫ U1_x_TK_open.ι) (by
    have hL : ((U_Y ⊓ V_Y).ι ≫ Y'_open.ι).opensRange = W_Z'_open ⊓ U1_x_TK_open := by
      have hpre : U_Y ⊓ V_Y = Y'_open.ι ⁻¹ᵁ (W_Z'_open ⊓ U1_x_TK_open) := rfl
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hpre,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (inf_le_left.trans W_Z'_open_le_Y'_open)]
    have hR : (WM'_open.ι ≫ U1_x_TK_open.ι).opensRange = W_Z'_open ⊓ U1_x_TK_open := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, ← W_Z'_open_inf_U1,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) (hL.trans hR.symm)).trans
        (Scheme.Hom.coe_opensRange _)))

lemma eUV_Y_hom_fac :
    eUV_Y.hom ≫ WM'_open.ι ≫ U1_x_TK_open.ι = (U_Y ⊓ V_Y).ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma eUV_Y_hom_sq :
    eUV_Y.hom ≫ WM'_open.ι =
      Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y) ≫ eV_Y.hom := by
  rw [← cancel_mono U1_x_TK_open.ι, Category.assoc, Category.assoc, eUV_Y_hom_fac,
    eV_Y_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]

lemma hUY_cov : Nonempty (FinAffineCover U_Y.toScheme) :=
  ⟨coverPullbackIso eW_Y (Classical.choice hWZ'_cov)⟩

lemma hVY_cov : Nonempty (FinAffineCover V_Y.toScheme) :=
  ⟨coverPullbackIso eV_Y cov20⟩

lemma hUVY_cov : Nonempty (FinAffineCover (U_Y ⊓ V_Y).toScheme) :=
  ⟨coverPullbackIso eUV_Y covWM'⟩

def globalSupportIso0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4 :=
  let e_id := H_dR_support_iso
    (sX₁ := sCxTK) (sX₂ := sCxTK)
    (sU₁ := W_Z'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
    (j₁ := C_x_TK.homOfLE W_Z'_open_le_Y'_open ≫ Y'_open.ι) (j₂ := W_Z'_open.ι)
    (by rw [Category.assoc, ← Category.assoc, Scheme.homOfLE_ι]) rfl
    (Iso.refl C_x_TK) (Iso.refl W_Z'_open.toScheme) (Category.id_comp _) (Category.id_comp _)
    (by simp [Scheme.homOfLE_ι]) hCxTK_cov hCxTK_cov hWZ'_cov hWZ'_cov 4
  let e_res := LinearEquiv.ofBijective
    (H_dR_support_restrict (jU := Y'_open.ι) (jW := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      (sX := sCxTK) (sU := Y'_open.ι ≫ sCxTK) (sW := W_Z'_open.ι ≫ sCxTK)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hCxTK_cov hY'_cov hWZ'_cov 4)
    (H_dR_support_restrict_bijective (j := Y'_open.ι) (i := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      (sX := sCxTK) (sU := Y'_open.ι ≫ sCxTK) (sW := W_Z'_open.ι ≫ sCxTK)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hCxTK_cov hY'_cov hWZ'_cov 4
      (Y'_support_vanish_below_six hTK_purity 4 (by omega))
      (Y'_support_vanish_below_six hTK_purity 5 (by omega)))
  e_id.trans e_res

def globalSupportIso1 :
    H_dR_support (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 :=
  H_dR_support_iso
    (sX₁ := Y'_open.ι ≫ sCxTK) (sX₂ := Y'_open.ι ≫ sCxTK)
    (sU₁ := U_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
    (j₁ := U_Y.ι) (j₂ := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl Y'_open.toScheme) eW_Y (Category.id_comp _)
    (by rw [← Category.assoc, eW_Y_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact eW_Y_hom_homOfLE)
    hY'_cov hY'_cov hUY_cov hWZ'_cov 4

def globalSupportIso2 :
    H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 ≃ₗ[K]
      H_dR_support (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 :=
  H_dR_support_excision (Y'_open.ι ≫ sCxTK) U_Y_sup_V_Y hY'_cov hUY_cov hVY_cov hUVY_cov 4

/-- Definitional structure-morphism compatibility `WM'_open.ι ≫ sU1xTK = sWM'`. -/
lemma sWM'_eq : WM'_open.ι ≫ sU1xTK = sWM' := rfl

/-- Definitional structure-morphism compatibility `U1_x_TK_open.ι ≫ sCxTK = sU1xTK`. -/
lemma sU1xTK_eq : U1_x_TK_open.ι ≫ sCxTK = sU1xTK := rfl

def globalSupportIso3 :
    H_dR_support sWM'_eq hU1xTK_cov hWM'_cov 4 ≃ₗ[K]
      H_dR_support (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 :=
  H_dR_support_iso
    (sX₁ := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sX₂ := sU1xTK)
    (sU₁ := (U_Y ⊓ V_Y).ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := sWM')
    (j₁ := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y)) (j₂ := WM'_open.ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) sWM'_eq
    eV_Y eUV_Y
    (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
    (by
      rw [sWM', sU1xTK]
      simpa only [Category.assoc] using congrArg (· ≫ sCxTK) eUV_Y_hom_fac)
    eUV_Y_hom_sq hVY_cov hU1xTK_cov hUVY_cov hWM'_cov 4

/-- Canonical purity-excision isomorphism
`H⁴_{C×T \ W_{Z'}}(C ×_K T_K) ≃ₗ[K] H⁴_{M'}(U₁ ×_K T_K)` given `hTK_purity`. -/
def globalGysinSupportEquiv
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support sWM'_eq hU1xTK_cov hWM'_cov 4 :=
  (globalSupportIso0 hTK_purity).trans
    (globalSupportIso1.trans (globalSupportIso2.trans globalSupportIso3.symm))

/-- **Global Supported Gysin Class** `[\bar M'] ∈ H⁴_{C×T \ W_{Z'}}(C ×_K T_K / K)`. -/
def globalGysinSupportClass
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 :=
  (globalGysinSupportEquiv hTK_purity).symm gysinClassM'

/-- **Global de Rham Gysin Class** `γ_glob ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def globalGysinClass
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR sCxTK hCxTK_cov 4 :=
  H_dR_support_to_H_dR (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4
    (globalGysinSupportClass hTK_purity)

/-! ### 3.3: `K`-Morphisms `omegaTK`, `sigmaTK` and Bi-Eigenprojection Invariance on `C ×_K A₀` -/

private theorem projMap_comp_sTK {φ : TKGrad →+*ᵍ TKGrad}
    {hφ_irr : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map φ}
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c)) :
    Proj.map φ hφ_irr ≫ sTK = sTK := by
  refine (Proj.mapAffineOpenCover φ hφ_irr).openCover.hom_ext _ _ fun s => ?_
  let n : ℕ := s.1.1
  have hn : 0 < n := s.1.2
  let x : CyclicGradRing K FptSymbols.genericH := s.2.1
  have hx : x ∈ TKGrad n := s.2.2
  change Proj.awayι TKGrad (φ x) (φ.map_mem hx) hn ≫ Proj.map φ hφ_irr ≫ sTK =
    Proj.awayι TKGrad (φ x) (φ.map_mem hx) hn ≫ sTK
  rw [Proj.awayι_comp_map_assoc φ hφ_irr hn x hx,
    sTK, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h1 : (HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers x)) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  have h2 : (HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers (φ x))) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  change (HomogeneousLocalization.Away.map φ x
      ((HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers x)) (tkZeroEquiv c))).val =
    ((HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers (φ x))) (tkZeroEquiv c)).val
  rw [h1, h2, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  simp only [tkZeroEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, hφ_K c]
  congr 1
  exact Subtype.ext (by change φ 1 = 1; exact map_one φ)

/-- `omegaTK : T_K ⟶ T_K` is a `K`-morphism over `Spec K`. -/
theorem omegaTK_comp_sTK : omegaTK ≫ sTK = sTK :=
  projMap_comp_sTK fun _ => by
    apply CyclicGradRing.ext
    · rfl
    · exact smul_zero zeta3K
    · exact smul_zero (zeta3K ^ 2)

/-- `sigmaTK : T_K ⟶ T_K` is a `K`-morphism over `Spec K`. -/
theorem sigmaTK_comp_sTK : sigmaTK ≫ sTK = sTK :=
  projMap_comp_sTK fun c => by
    apply CyclicGradRing.ext
    · change CyclicGradRing.sigmaPoly K (MvPolynomial.C c) = MvPolynomial.C c
      exact MvPolynomial.eval₂Hom_C _ _ c
    · exact map_zero (CyclicGradRing.sigmaPoly K)
    · exact map_zero (CyclicGradRing.sigmaPoly K)

/-- Product endomorphism `id_C × f : C ×_K T_K ⟶ C ×_K T_K` induced by any `K`-endomorphism
`f : T_K ⟶ T_K`. -/
def prodIdMap (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) : C_x_TK ⟶ C_x_TK :=
  pullback.map sC sTK sC sTK (𝟙 curveC) f (𝟙 SpecK) (by simp) (by simp [hf])

lemma prodIdMap_comp_sCxTK (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    prodIdMap f hf ≫ sCxTK = sCxTK := by
  dsimp only [prodIdMap, sCxTK]
  rw [← Category.assoc, pullback.lift_fst, Category.comp_id]

lemma prodIdMap_comp_π₂ (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    prodIdMap f hf ≫ prodDataCxTK.π₂ = prodDataCxTK.π₂ ≫ f :=
  pullback.lift_snd _ _ _

lemma prodIdMap_comp (f g : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) (hg : g ≫ sTK = sTK) :
    prodIdMap f hf ≫ prodIdMap g hg = prodIdMap (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext
  · simp only [prodIdMap, pullback.map, Category.comp_id, Category.assoc, pullback.lift_fst]
  · simp only [prodIdMap, pullback.map, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd]

lemma prodIdMap_id : prodIdMap (𝟙 T_K) (Category.id_comp sTK) = 𝟙 C_x_TK := by
  apply pullback.hom_ext
  · simp only [prodIdMap, pullback.map, Category.id_comp, Category.comp_id, pullback.lift_fst]
  · simp only [prodIdMap, pullback.map, Category.id_comp, Category.comp_id, pullback.lift_snd]

def biEigenProj (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK) (n : ℤ) :
    H_dR sCxTK hCxTK_cov n →ₗ[K] H_dR sCxTK hCxTK_cov n :=
  let pσ := H_dR_pullback (prodIdMap_comp_sCxTK σ_T hσ) hCxTK_cov hCxTK_cov n
  let pω := H_dR_pullback (prodIdMap_comp_sCxTK ω_T hω) hCxTK_cov hCxTK_cov n
  let pω2 := H_dR_pullback (prodIdMap_comp_sCxTK (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]))
    hCxTK_cov hCxTK_cov n
  ((2 : K)⁻¹ • (LinearMap.id - pσ)).comp
    ((3 : K)⁻¹ • (LinearMap.id + (zeta3K ^ 2) • pω + zeta3K • pω2))

/-- Bundle for Section 3 (`GlobalExtension`): restriction to `U₁ × T_K`, vanishing on `C × A₀`,
and bi-eigenprojection vanishing on `C × A₀`. -/
structure PurityGlobalExtBundle : Prop where
  globalGysinClass_restrict_U1 :
    ∀ (hTK_purity : ∀ q : ℤ, q < 4 →
        Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)),
      H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
          (globalGysinClass hTK_purity) =
        H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM'
  globalGysinClass_restrict_U1_eq_cocycle :
    ∀ (hTK_purity : ∀ q : ℤ, q < 4 →
        Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)),
      H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
          (globalGysinClass hTK_purity) =
        H_dR_equiv sU1xTK hU1xTK_cov cov20 4
          ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed)
  globalGysinClass_restrict_A0 :
    ∀ (hTK_purity : ∀ q : ℤ, q < 4 →
        Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)),
      H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
          (globalGysinClass hTK_purity) = 0
  prodIdMap_pullback_restrict_A0_eq_zero :
    ∀ (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK),
      A0_open ≤ f ⁻¹ᵁ A0_open → ∀ (n : ℤ) (α : H_dR sCxTK hCxTK_cov n),
      H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n α = 0 →
      H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n
          (H_dR_pullback (prodIdMap_comp_sCxTK f hf) hCxTK_cov hCxTK_cov n α) = 0
  globalGysinClass_biEigen_restrict_A0 :
    ∀ (hTK_purity : ∀ q : ℤ, q < 4 →
        Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q))
      (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK),
      ω_T ⁻¹ᵁ A0_open = A0_open → σ_T ⁻¹ᵁ A0_open = A0_open →
      H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
          (biEigenProj ω_T σ_T hω hσ 4 (globalGysinClass hTK_purity)) = 0
  globalGysinClass_omegaSigma_biEigen_restrict_A0 :
    ∀ (hTK_purity : ∀ q : ℤ, q < 4 →
        Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)),
      H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
          (biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4
            (globalGysinClass hTK_purity)) = 0

end FptPurityGlobal

end



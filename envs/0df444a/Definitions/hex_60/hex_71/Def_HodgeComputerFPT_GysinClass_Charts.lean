-- Prove2me | Definitions.hex_60.hex_71.Def_HodgeComputerFPT_GysinClass_Charts
-- name    : HodgeComputerFPT_GysinClass_Charts
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:26:21.788678+00:00
-- url     : https://prove2.me/theorems/60716587-7278-5dad-b7b3-97db5f8b6b31
-- title:
--   # Part 1: Product Schemes `C ×_K T_K`, `U₁ ×_K T_K`, and Standard Covers -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinClass_Charts` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinClass.lean

import Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI
import Definitions.hex_50.hex_8f.Def_HodgeComputerFPT_GysinAlgAPI
import Definitions.hex_84.hex_cd.Def_HodgeComputerFormal_CechDeRham_KunnethPullback

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap FptCech

namespace FptGysinClass

/-! ## Part 1: Product Schemes `C ×_K T_K`, `U₁ ×_K T_K`, and Standard Covers -/

/-- The smooth proper product 4-fold `C ×_K T_K`. -/
abbrev C_x_TK : Scheme.{0} := pullback sC sTK

/-- Structure morphism `C ×_K T_K ⟶ Spec K`. -/
def sCxTK : C_x_TK ⟶ SpecK := pullback.fst sC sTK ≫ sC

/-- Künneth product data on `C ×_K T_K`. -/
def prodDataCxTK : KProdData sC sTK sCxTK := KProdData.ofPullback sC sTK

instance : C_x_TK.IsSeparated := inferInstance

/-- The open subset `U₁ ×_K T_K = π₁⁻¹(U₁)` inside `C ×_K T_K`. -/
def U1_x_TK_open : C_x_TK.Opens := prodDataCxTK.π₁ ⁻¹ᵁ curveU1

/-- The open subscheme `U₁ ×_K T_K` (strictly equal to `(π₁ ⁻¹ᵁ curveU1).toScheme`). -/
abbrev U1_x_TK : Scheme.{0} := U1_x_TK_open.toScheme

/-- Structure morphism `U₁ ×_K T_K ⟶ Spec K`. -/
def sU1xTK : U1_x_TK ⟶ SpecK := U1_x_TK_open.ι ≫ sCxTK

/-- Restricted Künneth product data on `U₁ ×_K T_K ≈ curveU1 ×_K T_K`. -/
def prodDataU1xTK : KProdData (curveU1.ι ≫ sC) sTK sU1xTK :=
  prodDataCxTK.restrictLeft curveU1

instance : U1_x_TK.IsSeparated := inferInstance

/-- Standard 2-open affine cover `{V₀, V_∞}` of `curveC`. -/
def curveCover2 : FinAffineCover curveC where
  m := 2
  open_ i := if i.1 = 0 then curveOpen false else curveOpen true
  isAffine i := by
    split_ifs <;> exact isAffineOpen_curveOpen _
  covers := by
    rw [eq_top_iff, ← iSup_curveOpen_eq_top]
    refine iSup_le fun b => ?_
    cases b
    · exact le_iSup_of_le ⟨0, by omega⟩ (le_refl _)
    · exact le_iSup_of_le ⟨1, by omega⟩ (le_refl _)

/-- Standard 1-open affine cover `{⊤}` of `curveU1.toScheme`. -/
abbrev curveU1Cover1 : FinAffineCover curveU1.toScheme where
  m := 1
  open_ _ := ⊤
  isAffine _ := by
    rw [← curveU1.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Opens.opensRange_ι]
    exact isAffineOpen_curveU1
  covers := by simp

/-- Standard 4-open affine cover `{D_+(x_k)}` of `T_K`. -/
abbrev tkCover4 : FinAffineCover T_K where
  m := 4
  open_ := tkOpen4
  isAffine := isAffineOpen_tkOpen4
  covers := iSup_tkOpen4_eq_top

/-- The 4 affine rectangles `R_k = U₁ × D_+(x_k)` covering `U₁ ×_K T_K`. -/
def rectOpen (k : Fin 4) : U1_x_TK.Opens :=
  prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)

lemma isAffineOpen_rectOpen (k : Fin 4) : IsAffineOpen (rectOpen k) := by
  have htop : IsAffineOpen (⊤ : curveU1.toScheme.Opens) := curveU1Cover1.isAffine 0
  exact prodDataU1xTK.rect_affine htop (isAffineOpen_tkOpen4 k)

lemma iSup_rectOpen_eq_top : ⨆ k : Fin 4, rectOpen k = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : prodDataU1xTK.π₂ x ∈ ⨆ k : Fin 4, tkOpen4 k := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
  exact ⟨k, ⟨trivial, hk⟩⟩

lemma rectOpen_eq_preimage (k : Fin 4) :
    rectOpen k = prodDataU1xTK.π₂ ⁻¹ᵁ tkOpen4 k := by
  apply Opens.ext; ext x
  change (prodDataU1xTK.π₁ x ∈ (⊤ : curveU1.toScheme.Opens) ∧ prodDataU1xTK.π₂ x ∈ tkOpen4 k) ↔ _
  simp

/-! ## Part 2: `K`-Algebra Coordinate Maps from `R₁` and `T_K` Charts into `Sec sU1xTK (rectOpen k)` -/

/-- Homogeneous localization ring of `T_K` on the chart `tkOpen4 k = D_+(ofBase x_k)`. -/
abbrev TKChartRing (k : Fin 4) : Type :=
  HomogeneousLocalization.Away TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))

/-- Canonical `K`-algebra structure on `TKChartRing k` via `tkZeroEquiv : K ≃+* TKGrad 0`. -/
def kToTKChartRing (k : Fin 4) : K →+* TKChartRing k :=
  (algebraMap (TKGrad 0) (TKChartRing k)).comp tkZeroEquiv.toRingHom

instance (k : Fin 4) : Algebra K (TKChartRing k) := (kToTKChartRing k).toAlgebra

private lemma secRes_secPullback {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a =
    (f.appLE U W (hWV.trans hVU)).hom a
  rw [Scheme.Hom.appLE_map]

private lemma secPullback_secRes {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a =
    (f.appLE U W (hWU'.trans (f.preimage_mono hU))).hom a
  rw [Scheme.Hom.map_appLE]

private lemma curveU1Hom_comp_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  have h0 : curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
    curveOpenCover.ι_glueMorphisms _ _ false
  rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
  rfl

/-- `K`-algebra isomorphism `R₁ ≃ₐ[K] Sec (curveU1.ι ≫ sC) ⊤`. -/
def r1SecEquiv : R1 ≃ₐ[K] Sec (curveU1.ι ≫ sC) ⊤ := by
  have hrange : curveU1Hom ''ᵁ ⊤ = curveU1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]; rfl
  have hle : ⊤ ≤ curveU1Hom ⁻¹ᵁ curveU1 := by
    rw [← hrange]; exact (curveU1Hom.preimage_image_eq ⊤).ge
  let φ : Sec sC curveU1 →+* R1 :=
    (curveU1Hom.appLE curveU1 ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom
  have hφ_bij : Function.Bijective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of R1)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq curveU1Hom hrange hle)
  have hφ_K : ∀ c : K, φ (algebraMap K (Sec sC curveU1) c) = algebraMap K R1 c := by
    intro c
    have h1 := KunnethPullbackAux.appLE_appLE_apply curveU1Hom sC ⊤ curveU1 ⊤
      (le_preimage_top sC curveU1) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq curveU1Hom_comp_sC ⊤ ⊤
      (hle.trans (curveU1Hom.preimage_mono (le_preimage_top sC curveU1)))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K R1))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K R1))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of R1)).hom.hom
      ((curveU1Hom.appLE curveU1 ⊤ hle).hom ((sC.appLE ⊤ curveU1 (le_preimage_top sC curveU1)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K R1 c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K R1))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of R1)).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K R1) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K R1))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K R1) hinv)
  let e1 : Sec sC curveU1 ≃ₐ[K] R1 :=
    AlgEquiv.ofBijective { __ := φ, commutes' := hφ_K } hφ_bij
  have him : curveU1.ι ''ᵁ ⊤ = curveU1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  let e2a : Sec sC curveU1 ≃ₐ[K] Sec sC (curveU1.ι ''ᵁ ⊤) :=
    AlgEquiv.ofAlgHom (secRes sC (le_of_eq him)) (secRes sC (le_of_eq him.symm))
      (by
        ext x
        exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq him) (le_of_eq him.symm)) x).trans
          (AlgHom.congr_fun (secRes_id sC _) x))
      (by
        ext x
        exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq him.symm) (le_of_eq him)) x).trans
          (AlgHom.congr_fun (secRes_id sC _) x))
  exact e1.symm.trans (e2a.trans (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤))

/-- The `K`-algebra map `R₁ →ₐ[K] Sec sU1xTK (rectOpen k)` via the first projection. -/
def fromR1 (k : Fin 4) : R1 →ₐ[K] Sec sU1xTK (rectOpen k) :=
  (secPullback prodDataU1xTK.h₁ (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).comp
    r1SecEquiv.toAlgHom

lemma secRes_fromR1 {k : Fin 4} {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (a : R1) :
    secRes sU1xTK hW (fromR1 k a) =
      secPullback prodDataU1xTK.h₁ (hW.trans (prodRect_le_fst _ _ ⊤ (tkOpen4 k))) (r1SecEquiv a) :=
  secRes_secPullback prodDataU1xTK.h₁ _ hW (r1SecEquiv a)

lemma fromR1_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (a : R1) :
    secRes sU1xTK hk (fromR1 k a) = secRes sU1xTK hℓ (fromR1 ℓ a) := by
  rw [secRes_fromR1, secRes_fromR1]

private lemma awayι_comp_sTK (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
        (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ sTK =
      Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k))) := by
  rw [sTK, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma awayι_preimage_tkOpen4 (k : Fin 4) :
    ⊤ ≤ (Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one) ⁻¹ᵁ tkOpen4 k := by
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  rw [← hrange]
  exact ιk.preimage_opensRange.ge

/-- Inverse `K`-algebra map `Sec sTK (tkOpen4 k) →ₐ[K] TKChartRing k`. -/
def tkChartSecInv (k : Fin 4) : Sec sTK (tkOpen4 k) →ₐ[K] TKChartRing k where
  toRingHom :=
    ((Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one).appLE (tkOpen4 k) ⊤ (awayι_preimage_tkOpen4 k) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom
  commutes' c := by
    let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle := awayι_preimage_tkOpen4 k
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιk sTK ⊤ (tkOpen4 k) ⊤
      (le_preimage_top sTK (tkOpen4 k)) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_sTK k) ⊤ ⊤
      (hle.trans (ιk.preimage_mono (le_preimage_top sTK (tkOpen4 k))))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      ((ιk.appLE (tkOpen4 k) ⊤ hle).hom ((sTK.appLE ⊤ (tkOpen4 k) (le_preimage_top sTK (tkOpen4 k))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K (TKChartRing k) c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (TKChartRing k)) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (TKChartRing k)))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K (TKChartRing k)) hinv)

private lemma tkChartSecInv_bijective (k : Fin 4) : Function.Bijective (tkChartSecInv k) := by
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk ''ᵁ ⊤ = tkOpen4 k := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  exact (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).commRingCatIsoToRingEquiv.bijective.comp
    (KunnethPullbackAux.bijective_appLE_of_eq ιk hrange (awayι_preimage_tkOpen4 k))

/-- `K`-algebra isomorphism `TKChartRing k ≃ₐ[K] Sec sTK (tkOpen4 k)`. -/
def tkChartSecEquiv (k : Fin 4) : TKChartRing k ≃ₐ[K] Sec sTK (tkOpen4 k) :=
  (AlgEquiv.ofBijective (tkChartSecInv k) (tkChartSecInv_bijective k)).symm

private lemma tkChartSecEquiv_symm_apply (k : Fin 4) (a : TKChartRing k)
    (hle : ⊤ ≤ (Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one) ⁻¹ᵁ tkOpen4 k) :
    (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      (((Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
        (ofBase_X_mem_TKGrad k) Nat.zero_lt_one).appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k a)) = a := by
  change tkChartSecInv k (tkChartSecEquiv k a) = a
  exact (AlgEquiv.ofBijective (tkChartSecInv k) (tkChartSecInv_bijective k)).apply_symm_apply a

/-- The `K`-algebra map `TKChartRing k →ₐ[K] Sec sU1xTK (rectOpen k)` via the second projection. -/
def fromTK (k : Fin 4) : TKChartRing k →ₐ[K] Sec sU1xTK (rectOpen k) :=
  (secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).comp
    (tkChartSecEquiv k).toAlgHom

/-- Homogeneous ratio `ofBase(X_j) / ofBase(X_k)` in `TKChartRing k`. -/
def tkCoordAlg (k j : Fin 4) : TKChartRing k :=
  HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 1
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (by simpa using ofBase_X_mem_TKGrad j)

lemma uTK_mem_TKGrad : uTK ∈ TKGrad (2 • 1) := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · simp [uTK, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_one]
  · simp [uTK, CyclicGradRing.uGen]

/-- Homogeneous ratio `u / ofBase(X_k)²` in `TKChartRing k`. -/
def tkUAlg (k : Fin 4) : TKChartRing k :=
  HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 2 uTK uTK_mem_TKGrad

lemma tkCoordAlg_self (k : Fin 4) : tkCoordAlg k k = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [tkCoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]

lemma tkUAlg_cube_add_H (k : Fin 4) :
    (tkUAlg k) ^ 3 + MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
        FptSymbols.genericH = 0 := by
  have hval : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
    intro d P hP
    apply HomogeneousLocalization.val_injective
    change (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P).val =
      Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
        (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
          Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)))
    rw [P.as_sum, map_sum, MvPolynomial.eval₂_sum]
    have hterm : ∀ m ∈ P.support,
        (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
            (MvPolynomial.monomial m (P.coeff m))).val =
          Localization.mk
            (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
            (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
              Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
              Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
      intro m hm
      have hdeg : ∑ i : Fin 4, m i = d := by
        have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
        rw [← hw]
        exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi)).symm
      rw [MvPolynomial.eval₂_monomial, HomogeneousLocalization.val_mul]
      have hc : (algebraMap K (TKChartRing k) (P.coeff m)).val =
          Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 := by
        rfl
      have hprod : (m.prod fun i e => tkCoordAlg k i ^ e).val =
          Localization.mk
            (CyclicGradRing.ofBase (H := FptSymbols.genericH) (m.prod fun i e => (MvPolynomial.X i) ^ e))
            (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
              Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
              Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        rw [Finsupp.prod, Finsupp.prod, map_prod]
        have hstep : ∀ s : Finset (Fin 4),
            (∏ i ∈ s, tkCoordAlg k i ^ m i).val =
              Localization.mk
                (CyclicGradRing.ofBase (H := FptSymbols.genericH) (∏ i ∈ s, (MvPolynomial.X i) ^ m i))
                (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ (∑ i ∈ s, m i),
                  Submonoid.pow_mem _ (Submonoid.mem_powers _) (∑ i ∈ s, m i)⟩ :
                  Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, HomogeneousLocalization.val_mul, ih,
              Finset.prod_insert hi, Finset.sum_insert hi, map_mul]
            have hpow : (tkCoordAlg k i ^ m i).val =
                Localization.mk
                  (CyclicGradRing.ofBase (H := FptSymbols.genericH) ((MvPolynomial.X i) ^ m i))
                  (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ m i,
                    Submonoid.pow_mem _ (Submonoid.mem_powers _) (m i)⟩ :
                    Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
              rw [HomogeneousLocalization.val_pow, tkCoordAlg, HomogeneousLocalization.Away.mk,
                HomogeneousLocalization.val_mk, Localization.mk_pow, map_pow]
              congr 1; apply Subtype.ext; simp [pow_one]
            rw [hpow, Localization.mk_mul]
            congr 1; apply Subtype.ext; exact (pow_add _ _ _).symm
        have hsup := hstep m.support
        have hsum_eq : ∑ i ∈ m.support, m i = d := by
          rw [← hdeg]
          exact Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi)
        rw [hsum_eq] at hsup
        simpa only [map_prod] using hsup
      rw [hc, hprod, Localization.mk_mul, one_mul, ← map_mul, MvPolynomial.monomial_eq]
    have hsum_val : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → TKChartRing k),
        (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp [HomogeneousLocalization.val_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
    rw [hsum_val]
    calc ∑ m ∈ P.support, (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
            (MvPolynomial.monomial m (P.coeff m))).val
        = ∑ m ∈ P.support, Localization.mk
            (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
            (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
              Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
              Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
          Finset.sum_congr rfl hterm
      _ = Localization.mk
            (∑ m ∈ P.support, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
            (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
              Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
              Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
          clear hterm hP
          induction P.support using Finset.induction_on with
          | empty => simp [Localization.mk_zero]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
  rw [hval FptSymbols.genericH genericH_isHomogeneous]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_pow]
  have hu_val : (tkUAlg k).val =
      Localization.mk uTK
        (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 2,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) 2⟩ :
          Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
    HomogeneousLocalization.val_mk _
  have hH_val : (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 6
      (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH)
      (by simpa [ofBaseGraded] using ofBaseGraded.map_mem genericH_isHomogeneous)).val =
      Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH)
        (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 6,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) 6⟩ :
          Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
    HomogeneousLocalization.val_mk _
  rw [hu_val, hH_val, Localization.mk_pow]
  have hpow : (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 2,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) 2⟩ :
        Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) ^ 3 =
      ⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 6,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) 6⟩ := by
    apply Subtype.ext; simp [← pow_mul]
  rw [hpow, Localization.add_mk_self, uTK, CyclicGradRing.uGen_cube, neg_add_cancel,
    Localization.mk_zero]
  exact HomogeneousLocalization.val_zero.symm

private lemma specMap_comp_appLE_apply {R S : CommRingCat.{0}} (f : R ⟶ S)
    {X : Scheme.{0}} (ι : Spec R ⟶ X) (ι' : Spec S ⟶ X) (hmap : ι' = Spec.map f ≫ ι)
    {U V : X.Opens} (hVU : V ≤ U)
    (hle : ⊤ ≤ ι ⁻¹ᵁ U) (hle' : ⊤ ≤ ι' ⁻¹ᵁ V)
    (s : Γ(X, U)) (a : R)
    (hinv : (Scheme.ΓSpecIso R).hom.hom ((ι.appLE U ⊤ hle).hom s) = a) :
    (Scheme.ΓSpecIso S).hom.hom
      ((ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s)) = f.hom a := by
  have hcomp := KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ι U ⊤ ⊤ hle le_top s
  have hres_eq : (ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s) =
      (ι'.appLE U ⊤ (hle'.trans (ι'.preimage_mono hVU))).hom s := by
    change (X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s = _
    rw [Scheme.Hom.map_appLE]
  have heq2 := KunnethPullbackAux.appLE_eq_of_eq hmap U ⊤ (hle'.trans (ι'.preimage_mono hVU))
  have h3 : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [hres_eq, congrArg (fun m => m.hom s) heq2, ← hcomp, h3]
  have hnat : (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := Scheme.ΓSpecIso_naturality f
  have h4 := congrArg (fun m => m.hom ((ι.appLE U ⊤ hle).hom s)) hnat
  exact h4.trans (congrArg f.hom hinv)

end FptGysinClass



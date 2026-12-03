-- Prove2me | Definitions.hex_02.hex_d4.Def_HodgeComputerFPT_PurityGlobal_Core
-- name    : HodgeComputerFPT_PurityGlobal_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:48.635634+00:00
-- url     : https://prove2.me/theorems/02d49030-517f-5bfb-906f-a4f9a3a554ee
-- title:
--   PurityGlobal Core: Opens, Rectangles, Cover Witnesses, and Theorem Bundles
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_63.hex_bd.Def_HodgeComputerFPT_GysinClassAPI
import Definitions.hex_ac.hex_aa.Def_HodgeComputerFPT_PurityBadLocusAPI
import Definitions.hex_6f.hex_eb.Def_HodgeComputerFormal_CechDeRham_PurityKunnethAPI

/-!
# PurityGlobal Core: Opens, Rectangles, Cover Witnesses, and Theorem Bundles
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

def specOpenSecEquiv {X : Scheme.{0}} {sX : X ⟶ SpecK}
    (A : Type) [CommRing A] [Algebra K A]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U) :
    A ≃ₐ[K] Sec sX U := by
  have hrange : ιA ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact hU
  have hle : ⊤ ≤ ιA ⁻¹ᵁ U := by
    rw [← hrange]; exact (ιA.preimage_image_eq ⊤).ge
  let φ : Sec sX U →+* A :=
    (ιA.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom
  have hφ_bij : Function.Bijective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιA hrange hle)
  have hφ_K : ∀ c : K, φ (algebraMap K (Sec sX U) c) = algebraMap K A c := by
    intro c
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιA sX ⊤ U ⊤
      (le_preimage_top sX U) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq hιA_s ⊤ ⊤
      (hle.trans (ιA.preimage_mono (le_preimage_top sX U)))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K A))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      ((ιA.appLE U ⊤ hle).hom ((sX.appLE ⊤ U (le_preimage_top sX U)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K A c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K A) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K A))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K A) hinv)
  exact (AlgEquiv.ofBijective { __ := φ, commutes' := hφ_K } hφ_bij).symm

lemma curveGlueData_ι_false_sC :
    (curveGlueData.ι false : Spec (CommRingCat.of O0Ring) ⟶ curveC) ≫ sC =
      Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
  curveOpenCover.ι_glueMorphisms _ _ false

lemma curveGlueData_ι_true_sC :
    (curveGlueData.ι true : Spec (CommRingCat.of OInfRing) ⟶ curveC) ≫ sC =
      Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) :=
  curveOpenCover.ι_glueMorphisms _ _ true

def o0SecEquiv : O0Ring ≃ₐ[K] Sec sC (curveOpen false) :=
  specOpenSecEquiv O0Ring (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl

/-- `K`-algebra equivalence `OInfRing ≃ₐ[K] Sec sC (curveOpen true)`. -/
def oInfSecEquiv : OInfRing ≃ₐ[K] Sec sC (curveOpen true) :=
  specOpenSecEquiv OInfRing (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl

def A0_open : T_K.Opens := A_0

lemma G_mem_TKGrad :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) G ∈ TKGrad G_deg := by
  refine ⟨G_isHomogeneous, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]

/-- The bad-locus avoidance affine open `D_+(G) ⊂ T_K`. -/
def G_open : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) G)

lemma isAffineOpen_G_open : IsAffineOpen G_open :=
  Proj.isAffineOpen_basicOpen TKGrad _ G_mem_TKGrad G_deg_pos

/-- The union `U_{FG} = A₀ ∪ D_+(G) ⊂ T_K` (complement has codimension ≥ 2 in `T_K`). -/
def U_FG_open : T_K.Opens := A0_open ⊔ G_open

/-- The product-complement open `Y' = (U₁ × T_K) ∪ (C × U_{FG}) ⊂ C ×_K T_K`. -/
def Y'_open : C_x_TK.Opens :=
  prodComplementOpen prodDataCxTK.π₁ prodDataCxTK.π₂ curveU1 U_FG_open

/-! ### 2.3: Affine Rectangles on `C ×_K T_K` and Global Lifts `openTildeG0`, `openTildeGInf`, `W_Z'_open` -/

/-- Affine rectangle `V₀ × D_+(x_k) ⊂ C ×_K T_K`. -/
def rect0 (k : Fin 4) : C_x_TK.Opens :=
  prodRect prodDataCxTK.π₁ prodDataCxTK.π₂ (curveOpen false) (tkOpen4 k)

/-- Affine rectangle `V_∞ × D_+(x_k) ⊂ C ×_K T_K`. -/
def rectInf (k : Fin 4) : C_x_TK.Opens :=
  prodRect prodDataCxTK.π₁ prodDataCxTK.π₂ (curveOpen true) (tkOpen4 k)

lemma isAffineOpen_rect0 (k : Fin 4) : IsAffineOpen (rect0 k) :=
  prodDataCxTK.rect_affine (isAffineOpen_curveOpen false) (isAffineOpen_tkOpen4 k)

lemma isAffineOpen_rectInf (k : Fin 4) : IsAffineOpen (rectInf k) :=
  prodDataCxTK.rect_affine (isAffineOpen_curveOpen true) (isAffineOpen_tkOpen4 k)

def fromO0 (k : Fin 4) : O0Ring →ₐ[K] Sec sCxTK (rect0 k) :=
  (secPullback prodDataCxTK.h₁ (prodRect_le_fst _ _ _ _)).comp o0SecEquiv.toAlgHom

def fromOInf (k : Fin 4) : OInfRing →ₐ[K] Sec sCxTK (rectInf k) :=
  (secPullback prodDataCxTK.h₁ (prodRect_le_fst _ _ _ _)).comp oInfSecEquiv.toAlgHom

def fromTK0 (k : Fin 4) : TKChartRing k →ₐ[K] Sec sCxTK (rect0 k) :=
  (secPullback prodDataCxTK.h₂ (prodRect_le_snd _ _ _ _)).comp (tkChartSecEquiv k).toAlgHom

def fromTKInf (k : Fin 4) : TKChartRing k →ₐ[K] Sec sCxTK (rectInf k) :=
  (secPullback prodDataCxTK.h₂ (prodRect_le_snd _ _ _ _)).comp (tkChartSecEquiv k).toAlgHom

def coord0 (k j : Fin 4) : Sec sCxTK (rect0 k) := fromTK0 k (tkCoordAlg k j)

def coordInf (k j : Fin 4) : Sec sCxTK (rectInf k) := fromTKInf k (tkCoordAlg k j)

def dehom0 (k : Fin 4) : MvPolynomial (Fin 4) O0Ring →+* Sec sCxTK (rect0 k) :=
  MvPolynomial.eval₂Hom (fromO0 k).toRingHom (coord0 k)

def dehomInf (k : Fin 4) : MvPolynomial (Fin 4) OInfRing →+* Sec sCxTK (rectInf k) :=
  MvPolynomial.eval₂Hom (fromOInf k).toRingHom (coordInf k)

/-- Basic affine open `D_+(dehom0 k (tildeG0 i)) ⊂ V₀ × D_+(x_k) ⊂ C ×_K T_K`. -/
def openTildeG0 (i : Fin n0) (k : Fin 4) : C_x_TK.Opens :=
  C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) (dehom0 k (tildeG0 i)))

/-- Basic affine open `D_+(dehomInf k (tildeGInf j)) ⊂ V_∞ × D_+(x_k) ⊂ C ×_K T_K`. -/
def openTildeGInf (j : Fin nInf) (k : Fin 4) : C_x_TK.Opens :=
  C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) (dehomInf k (tildeGInf j)))

lemma isAffineOpen_openTildeG0 (i : Fin n0) (k : Fin 4) : IsAffineOpen (openTildeG0 i k) :=
  (isAffineOpen_rect0 k).basicOpen _

lemma isAffineOpen_openTildeGInf (j : Fin nInf) (k : Fin 4) : IsAffineOpen (openTildeGInf j k) :=
  (isAffineOpen_rectInf k).basicOpen _

/-- Unintersected union of `W_{M'}`, `C × A₀`, and the `n0 + nInf` bad-locus lift opens. -/
def W_Z'_raw : C_x_TK.Opens :=
  (U1_x_TK_open.ι ''ᵁ WM'_open) ⊔ (prodDataCxTK.π₂ ⁻¹ᵁ A0_open) ⊔
    (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2) ⊔
    (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2)

/-- The extended open complement `W_{Z'} ⊆ Y' ⊂ C ×_K T_K` of the closure `Z'` of `M'` inside `Y'`. -/
def W_Z'_open : C_x_TK.Opens := W_Z'_raw ⊓ Y'_open

lemma W_Z'_open_le_Y'_open : W_Z'_open ≤ Y'_open := inf_le_right

lemma U1_x_TK_open_le_Y'_open : U1_x_TK_open ≤ Y'_open := le_sup_left

lemma A0_le_W_Z'_open : prodDataCxTK.π₂ ⁻¹ᵁ A0_open ≤ W_Z'_open :=
  le_inf (le_sup_right.trans (le_sup_left.trans le_sup_left))
    ((prodDataCxTK.π₂.preimage_mono (le_sup_left : A0_open ≤ U_FG_open)).trans le_sup_right)

/-! ### 2.6: Finite Affine Cover Witnesses -/

theorem hA0_cov : Nonempty (FinAffineCover A0_open.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen isAffineOpen_A_0⟩

theorem hG_cov : Nonempty (FinAffineCover G_open.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen isAffineOpen_G_open⟩

theorem hU_FG_cov : Nonempty (FinAffineCover U_FG_open.toScheme) :=
  ⟨(FinAffineCover.ofIsAffineOpen isAffineOpen_A_0).sumOpens
    (FinAffineCover.ofIsAffineOpen isAffineOpen_G_open)⟩

theorem hCxTK_cov : Nonempty (FinAffineCover C_x_TK) :=
  ⟨prodDataCxTK.cover curveCover2 tkCover4⟩

theorem hY'_cov : Nonempty (FinAffineCover Y'_open.toScheme) :=
  prodComplementOpen_nonempty_cover prodDataCxTK curveU1 U_FG_open
    ⟨curveCover2⟩ ⟨tkCover4⟩ ⟨curveU1Cover1⟩ hU_FG_cov

theorem hCxA0_cov : Nonempty (FinAffineCover (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).toScheme) :=
  ⟨(prodDataCxTK.restrictRight A0_open).cover curveCover2 (FinAffineCover.ofIsAffineOpen isAffineOpen_A_0)⟩

theorem hU1xTK_cov : Nonempty (FinAffineCover U1_x_TK) := ⟨cov20⟩

theorem hWM'_cov : Nonempty (FinAffineCover WM') := ⟨covWM'⟩

/-- Bundle for Section 1 (`CurvePurity`): curve de Rham cohomology restriction and support purity. -/
structure PurityGlobalCurveBundle : Prop where
  curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0)
  curveC_H1_restrict_injective :
    Function.Injective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1)
  curveC_support_vanish_below_two :
    ∀ p : ℤ, p < 2 →
      Subsingleton (H_dR_support (j := curveU1.ι) (sX := sC) rfl ⟨curveCover2⟩ ⟨curveU1Cover1⟩ p)

/-- Bundle for Section 2 (`OpenGeometry`): `W_Z'` restriction, covering, and finite affine cover. -/
structure PurityGlobalOpenGeomBundle : Prop where
  W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open
  W_Z'_open_sup_U1 : W_Z'_open ⊔ U1_x_TK_open = Y'_open
  hWZ'_cov : Nonempty (FinAffineCover W_Z'_open.toScheme)

end FptPurityGlobal

end



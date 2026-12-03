-- Prove2me | Definitions.hex_3e.hex_30.Def_HodgeComputerFPT_PurityGlobal_CurveCharts
-- name    : HodgeComputerFPT_PurityGlobal_CurveCharts
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:40:46.520713+00:00
-- url     : https://prove2.me/theorems/3e300851-42d9-53a0-9f0d-853b38716a67
-- title:
--   PurityGlobal CurveCharts: Curve Chart Equivalences, Overlap Maps, and `OpenGeomInf` Bundle
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_CurveCharts` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_02.hex_d4.Def_HodgeComputerFPT_PurityGlobal_Core

/-!
# PurityGlobal CurveCharts: Curve Chart Equivalences, Overlap Maps, and `OpenGeomInf` Bundle
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

lemma specOpenSecEquiv_symm_apply {X : Scheme.{0}} {sX : X ⟶ SpecK}
    (A : Type) [CommRing A] [Algebra K A]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U) (hle : ⊤ ≤ ιA ⁻¹ᵁ U) (x : Sec sX U) :
    (specOpenSecEquiv A ιA hιA_s U hU).symm x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom ((ιA.appLE U ⊤ hle).hom x) := rfl

lemma secRes_specOpenSecEquiv {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U)
    (ιB : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ιB]
    (hιB_s : ιB ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (V : X.Opens) (hV : ιB.opensRange = V)
    (hVU : V ≤ U) (φ : A →ₐ[K] B)
    (hfac : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ιA = ιB) (a : A) :
    secRes sX hVU (specOpenSecEquiv A ιA hιA_s U hU a) =
      specOpenSecEquiv B ιB hιB_s V hV (φ a) := by
  apply (specOpenSecEquiv B ιB hιB_s V hV).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  have hleA : ⊤ ≤ ιA ⁻¹ᵁ U := by rw [← hU]; exact ιA.preimage_opensRange.ge
  have hleB : ⊤ ≤ ιB ⁻¹ᵁ V := by rw [← hV]; exact ιB.preimage_opensRange.ge
  rw [specOpenSecEquiv_symm_apply B ιB hιB_s V hV hleB]
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
    ((X.presheaf.map (homOfLE hVU).op ≫ ιB.appLE V ⊤ hleB).hom
      (specOpenSecEquiv A ιA hιA_s U hU a)) = φ a
  rw [Scheme.Hom.map_appLE]
  have h2 := KunnethPullbackAux.appLE_eq_of_eq hfac.symm U ⊤ (hleB.trans (ιB.preimage_mono hVU))
  have h2' := congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
    (m.hom (specOpenSecEquiv A ιA hιA_s U hU a))) h2
  rw [h2']
  have h1 := KunnethPullbackAux.appLE_appLE_apply (Spec.map (CommRingCat.ofHom φ.toRingHom)) ιA
    U ⊤ ⊤ hleA le_top (specOpenSecEquiv A ιA hιA_s U hU a)
  rw [← h1]
  have h3 : (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [h3]
  have hnat : ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom) =
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom φ.toRingHom :=
    Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)
  have h4 := congrArg (fun m => m.hom ((ιA.appLE U ⊤ hleA).hom (specOpenSecEquiv A ιA hιA_s U hU a))) hnat
  refine h4.trans (congrArg φ ?_)
  change (specOpenSecEquiv A ιA hιA_s U hU).symm (specOpenSecEquiv A ιA hιA_s U hU a) = a
  exact AlgEquiv.symm_apply_apply _ a

def overlapToC : Spec (CommRingCat.of O0AwayT) ⟶ curveC :=
  Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫ curveGlueData.ι false

instance instIsOpenImmersion_overlapToC : IsOpenImmersion overlapToC :=
  @IsOpenImmersion.comp _ _ _ _ _ (curveGlueData.f_open false true)
    (curveGlueData.ι_isOpenImmersion false)

lemma overlapToC_eq_true :
    overlapToC =
      Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
        (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) ≫
      curveGlueData.ι true := by
  have hg := curveGlueData.glue_condition false true
  change curveGlueData.f false true ≫ curveGlueData.ι false = _
  rw [← hg]
  change (Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT))) ≫ curveGlueData.ι true = _
  rw [← Spec.map_comp]
  rfl

lemma overlapToC_opensRange :
    overlapToC.opensRange = curveOpen false ⊓ curveOpen true := by
  let iso : pullback (curveGlueData.ι false) (curveGlueData.ι true) ≅ Spec (CommRingCat.of O0AwayT) :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _)
      (curveGlueData.vPullbackConeIsLimit false true)
  have hfst : iso.inv ≫ pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) =
      curveGlueData.f false true :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.left
  have hcomp : overlapToC =
      iso.inv ≫ pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) ≫
        curveGlueData.ι false := by
    change curveGlueData.f false true ≫ curveGlueData.ι false = _
    rw [← Category.assoc, hfst]
  apply Opens.ext; ext x
  change x ∈ Set.range overlapToC ↔ x ∈ Set.range (curveGlueData.ι false) ∩ Set.range (curveGlueData.ι true)
  rw [← IsOpenImmersion.range_pullback_to_base_of_left (curveGlueData.ι false) (curveGlueData.ι true)]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨iso.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hcomp]
  · rintro ⟨y, rfl⟩
    refine ⟨iso.hom y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hcomp, ← Category.assoc, iso.hom_inv_id, Category.id_comp]

lemma overlapToC_sC :
    overlapToC ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0AwayT)) := by
  rw [overlapToC, Category.assoc, curveGlueData_ι_false_sC, ← Spec.map_comp]
  rfl

def o0AwayTSecEquiv : O0AwayT ≃ₐ[K] Sec sC (curveOpen false ⊓ curveOpen true) :=
  specOpenSecEquiv O0AwayT overlapToC overlapToC_sC
    (curveOpen false ⊓ curveOpen true) overlapToC_opensRange

lemma curveU1Hom_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  rw [curveU1Hom, Category.assoc, curveGlueData_ι_false_sC, ← Spec.map_comp]
  rfl

/-- `K`-algebra equivalence `R1 ≃ₐ[K] Sec sC curveU1`. -/
def r1CurveSecEquiv : R1 ≃ₐ[K] Sec sC curveU1 :=
  specOpenSecEquiv R1 curveU1Hom curveU1Hom_sC curveU1 rfl

lemma secRes_o0_to_overlap (a : O0Ring) :
    secRes sC (inf_le_left : curveOpen false ⊓ curveOpen true ≤ curveOpen false) (o0SecEquiv a) =
      o0AwayTSecEquiv (algebraMap O0Ring O0AwayT a) :=
  secRes_specOpenSecEquiv (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl
    overlapToC overlapToC_sC (curveOpen false ⊓ curveOpen true) overlapToC_opensRange
    inf_le_left (IsScalarTower.toAlgHom K O0Ring O0AwayT) rfl a

lemma secRes_oInf_to_overlap (b : OInfRing) :
    secRes sC (inf_le_right : curveOpen false ⊓ curveOpen true ≤ curveOpen true) (oInfSecEquiv b) =
      o0AwayTSecEquiv (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) :=
  secRes_specOpenSecEquiv (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl
    overlapToC overlapToC_sC (curveOpen false ⊓ curveOpen true) overlapToC_opensRange
    inf_le_right (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT))
    overlapToC_eq_true.symm b

lemma secRes_o0_to_u1 (a : O0Ring) :
    secRes sC curveU1_le_curveOpen_false (o0SecEquiv a) =
      r1CurveSecEquiv (algebraMap O0Ring R1 a) :=
  secRes_specOpenSecEquiv (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl
    curveU1Hom curveU1Hom_sC curveU1 rfl
    curveU1_le_curveOpen_false (IsScalarTower.toAlgHom K O0Ring R1) rfl a

lemma top_le_preimage_curveU1 : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveU1 :=
  fun x _ => x.2

lemma r1SecEquiv_eq_pullback (a : R1) :
    secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1 (r1CurveSecEquiv a) =
      r1SecEquiv a := by
  have h1 : ∀ x : Sec sC curveU1,
      secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1 x =
        KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤
          (secRes sC (le_of_eq (by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι])) x) := by
    intro x
    change (curveU1.ι.appLE curveU1 ⊤ _).hom x =
      (curveC.presheaf.map _ ≫ curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ _).hom x
    rw [Scheme.Hom.map_appLE]
  exact h1 (r1CurveSecEquiv a)

/-- Intermediate bundle for Section 2.2 + 2.4 (`basicOpen_ofBase_inf_tkOpen4` and `W_Z'_open_inf_U1`). -/
structure PurityGlobalOpenGeomInfBundle : Prop where
  basicOpen_ofBase_inf_tkOpen4 :
    ∀ {d : ℕ}, 0 < d → ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) K), P.IsHomogeneous d →
      Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k =
        T_K.basicOpen (secToΓ sTK (tkOpen4 k)
          (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))
  W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open

end FptPurityGlobal

end



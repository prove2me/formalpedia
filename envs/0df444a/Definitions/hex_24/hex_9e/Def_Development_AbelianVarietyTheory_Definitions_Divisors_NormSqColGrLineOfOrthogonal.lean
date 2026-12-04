-- Prove2me | Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T09:18:24.825151+00:00
-- url     : https://prove2.me/theorems/249eda4c-6f61-5170-8935-7eac7319472f
-- title:
--   Norm Sq Col Gr Line Of Orthogonal
-- statement:
--   Definitions and structural lemmas for Norm Sq Col Gr Line Of Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_89.hex_1d.Thm_GlobalTheory_det_mul_conjTranspose_eq_sum_norm_sq
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_det_submatrix_mul_eq_sum_minors
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
abbrev Rows (N : ℕ) (l : Fin (N + 1)) : Type := Set.powersetCard (Fin N) l
def plDim (N : ℕ) (l : Fin (N + 1)) : ℕ := N.choose l - 1
theorem card_rows (N : ℕ) (l : Fin (N + 1)) : Fintype.card (Rows N l) = plDim N l + 1 := by
  rw [plDim, Nat.sub_add_cancel (Nat.choose_pos l.is_le), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
def rowsEquiv (N : ℕ) (l : Fin (N + 1)) : Rows N l ≃ Fin (plDim N l + 1) :=
  Fintype.equivFinOfCardEq (card_rows N l)
def cols (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) : Matrix (Fin N) (Fin l) A :=
  g.submatrix id (Fin.castLE l.is_le)
def minor (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) (I : Rows N l) : A :=
  (g.submatrix (subsetEnum I) (Fin.castLE l.is_le)).det
def plVec (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) : Fin (plDim N l + 1) → A :=
  fun a => minor g l ((rowsEquiv N l).symm a)
@[simp] theorem plVec_rowsEquiv (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) (I : Rows N l) :
    plVec g l (rowsEquiv N l I) = minor g l I := by simp [plVec]
theorem minor_map (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) (I : Rows N l) :
    minor (g.map ψ) l I = ψ (minor g l I) := (ψ.map_det _).symm
theorem span_plVec (g : GL (Fin N) A) (l : Fin (N + 1)) : Ideal.span (Set.range (plVec g.1 l)) = ⊤ := by
  have h := det_submatrix_mul_eq_sum_minors (g⁻¹).1 g.1 (Fin.castLE l.is_le) (Fin.castLE l.is_le)
  rw [Units.inv_mul, submatrix_one _ (Fin.castLE_injective _), det_one] at h
  rw [Ideal.eq_top_iff_one, h]
  exact Ideal.sum_mem _ fun I _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨rowsEquiv N l I, plVec_rowsEquiv _ _ _⟩)
def volSq (g : Matrix (Fin N) (Fin N) ℂ) (l : Fin (N + 1)) : ℝ := ∑ I, ‖minor g l I‖ ^ 2
theorem volSq_eq_det (g : Matrix (Fin N) (Fin N) ℂ) (l : Fin (N + 1)) :
    (volSq g l : ℂ) = ((cols g l)ᴴ * cols g l).det := by
  have h := det_mul_conjTranspose_eq_sum_norm_sq (cols g l)ᴴ
  rw [conjTranspose_conjTranspose] at h
  rw [h, volSq]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← conjTranspose_submatrix, det_conjTranspose, norm_star]
  rfl
theorem volSq_of_orthogonal {g : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℝ}
    (h : gᴴ * g = diagonal fun i => (d i : ℂ)) (l : Fin (N + 1)) :
    volSq g l = ∏ i : Fin l, d (Fin.castLE l.is_le i) := by
  have e : (cols g l)ᴴ * cols g l = (gᴴ * g).submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le) := rfl
  apply Complex.ofReal_injective
  rw [volSq_eq_det, e, h, submatrix_diagonal _ _ (Fin.castLE_injective _), det_diagonal]
  simp
end Minor
section Ring
variable (ι : Type) [Fintype ι] (N : ℕ) {A B : Type} [CommRing A] [CommRing B]
def genDet : MvPolynomial (ι × Fin N × Fin N) ℤ :=
  ∏ τ, (Matrix.of fun i j => MvPolynomial.X (τ, i, j)).det
variable {ι N} in

theorem eval₂_genDet (g : ι → Matrix (Fin N) (Fin N) A) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) (fun x => g x.1 x.2.1 x.2.2) (genDet ι N) = ∏ τ, (g τ).det := by
  rw [genDet, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp
theorem genDet_ne_zero : genDet ι N ≠ 0 := fun h => by
  have := eval₂_genDet (ι := ι) (fun _ => (1 : Matrix (Fin N) (Fin N) ℤ))
  simp [h] at this
abbrev GLRing : Type := Localization.Away (genDet ι N)
instance : IsDomain (GLRing ι N) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (genDet_ne_zero ι N))
def univGL (τ : ι) : GL (Fin N) (GLRing ι N) :=
  GeneralLinearGroup.mk'' (Matrix.of fun i j => algebraMap _ _ (MvPolynomial.X (R := ℤ) (τ, i, j))) (by
    classical
    have h : IsUnit (algebraMap _ (GLRing ι N) (∏ τ, (Matrix.of fun i j => MvPolynomial.X (R := ℤ) (τ, i, j)).det)) :=
      IsLocalization.Away.algebraMap_isUnit (S := GLRing ι N) (genDet ι N)
    rw [map_prod] at h
    have := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ τ)) h
    rwa [RingHom.map_det] at this)
variable {ι N}
theorem univGL_apply (τ : ι) (i j : Fin N) :
    (univGL ι N τ).1 i j = algebraMap _ _ (MvPolynomial.X (R := ℤ) (τ, i, j)) := rfl
def evalGL (g : ι → GL (Fin N) A) : GLRing ι N →+* A :=
  IsLocalization.Away.lift (genDet ι N)
    (g := MvPolynomial.eval₂Hom (Int.castRingHom A) fun x => (g x.1).1 x.2.1 x.2.2) (by
      rw [eval₂_genDet fun τ => (g τ).1]
      exact IsUnit.prod_univ_iff.2 fun τ => (isUnit_iff_isUnit_det _).1 (g τ).isUnit)
theorem evalGL_X (g : ι → GL (Fin N) A) (x : ι × Fin N × Fin N) :
    evalGL g (algebraMap _ _ (MvPolynomial.X (R := ℤ) x)) = (g x.1).1 x.2.1 x.2.2 := by
  rw [evalGL, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']
theorem map_evalGL_univGL (g : ι → GL (Fin N) A) (τ : ι) :
    GeneralLinearGroup.map (evalGL g) (univGL ι N τ) = g τ := by
  ext i j
  rw [GeneralLinearGroup.map_apply, univGL_apply, evalGL_X]
end Ring
def toZ (X : Scheme.{0}) : X ⟶ Sp ℤ := specZIsTerminal.from X
theorem toZ_ext {X : Scheme.{0}} (f g : X ⟶ Sp ℤ) : f = g := specZIsTerminal.hom_ext f g
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
abbrev Amb : Scheme.{0} := ∏ᶜ fun k => PSpace ℤ (plDim N (l k))
omit [Fintype ι] in

def plPt (g : ι → GL (Fin N) A) : Sp A ⟶ Amb l :=
  Pi.lift fun k => pt (Int.castRingHom A) (plVec (g (a k)).1 (l k)) (span_plVec _ _)
omit [Fintype ι] in

@[reassoc] theorem plPt_π (g : ι → GL (Fin N) A) (k : κ) :
    plPt a l g ≫ Pi.π _ k = pt (Int.castRingHom A) (plVec (g (a k)).1 (l k)) (span_plVec _ _) :=
  Pi.lift_π _ _
omit [Fintype ι] in

@[reassoc] theorem spMap_plPt (ψ : A →+* B) (g : ι → GL (Fin N) A) :
    spMap ψ ≫ plPt a l g = plPt a l fun τ => GeneralLinearGroup.map ψ (g τ) :=
  Pi.hom_ext _ _ fun k => by
    rw [Category.assoc, plPt_π, plPt_π, spMap_pt]
    congr 1
    · exact RingHom.ext_int _ _
    · exact funext fun c => (minor_map ψ _ _ _).symm
instance : QuasiCompact (plPt a l (univGL ι N)) := quasiCompact_of_noetherianSpace_source _
def Part : Scheme.{0} := (plPt a l (univGL ι N)).image
def plEmb : Part a l ⟶ Amb l := (plPt a l (univGL ι N)).imageι
instance : IsClosedImmersion (plEmb a l) :=
  inferInstanceAs (IsClosedImmersion (plPt a l (univGL ι N)).imageι)
instance : IsIntegral (Part a l) := isIntegral_image _
def orbit : Sp (GLRing ι N) ⟶ Part a l := (plPt a l (univGL ι N)).toImage
instance : IsSchemeTheoreticallyDominant (orbit a l) := schemeDominant_toImage _
def flagPt (g : ι → GL (Fin N) A) : Sp A ⟶ Part a l := spMap (evalGL g) ≫ orbit a l
@[reassoc] theorem flagPt_plEmb (g : ι → GL (Fin N) A) : flagPt a l g ≫ plEmb a l = plPt a l g := by
  rw [flagPt, Category.assoc]
  erw [Scheme.Hom.toImage_imageι]
  simp only [spMap_plPt, map_evalGL_univGL]
@[reassoc] theorem spMap_flagPt (ψ : A →+* B) (g : ι → GL (Fin N) A) :
    spMap ψ ≫ flagPt a l g = flagPt a l fun τ => GeneralLinearGroup.map ψ (g τ) := by
  rw [← cancel_mono (plEmb a l), Category.assoc, flagPt_plEmb, flagPt_plEmb, spMap_plPt]
theorem flagPt_eq_iff (g h : ι → GL (Fin N) A) : flagPt a l g = flagPt a l h ↔
    ∀ k, ∃ u : Aˣ, ∀ I, minor (h (a k)).1 (l k) I = u * minor (g (a k)).1 (l k) I := by
  rw [← cancel_mono (plEmb a l), flagPt_plEmb, flagPt_plEmb]
  refine ⟨fun e k => ?_, fun e => Pi.hom_ext _ _ fun k => ?_⟩
  · have := congrArg (· ≫ Pi.π _ k) e
    simp only [plPt_π] at this
    obtain ⟨u, hu⟩ := (pt_eq_pt_iff _ _ _).1 this
    exact ⟨u, fun I => by simpa [Units.smul_def] using congrFun hu (rowsEquiv _ _ I)⟩
  · obtain ⟨u, hu⟩ := e k
    rw [plPt_π, plPt_π]
    exact (pt_eq_pt_iff _ _ _).2 ⟨u, funext fun c => hu _⟩
abbrev str : Part a l ⟶ Sp ℤ := toZ _
def comap {ι' κ' : Type} [Fintype ι'] [Finite κ'] (a' : κ' → ι') (f : ι' → ι) (e : κ' → κ)
    (h : ∀ k, a (e k) = f (a' k)) : Part a l ⟶ Part a' (fun k => l (e k)) :=
  closureMap (plPt a l (univGL ι N)) (plPt a' (fun k => l (e k)) (univGL ι' N)) (spMap (evalGL (univGL ι N ∘ f)))
    (Pi.lift fun k => Pi.π _ (e k)) (Pi.hom_ext _ _ fun k => by
      simp only [spMap_plPt, map_evalGL_univGL, Category.assoc, Pi.lift_π, plPt_π, Function.comp_apply, h])
@[reassoc] theorem comap_plEmb_π {ι' κ' : Type} [Fintype ι'] [Finite κ'] (a' : κ' → ι') (f : ι' → ι) (e : κ' → κ)
    (h : ∀ k, a (e k) = f (a' k)) (k : κ') :
    comap a l a' f e h ≫ plEmb a' (fun k => l (e k)) ≫ Pi.π _ k = plEmb a l ≫ Pi.π _ (e k) := by
  have e₁ : comap a l a' f e h ≫ plEmb a' (fun k => l (e k)) = plEmb a l ≫ Pi.lift fun k => Pi.π _ (e k) :=
    closureMap_imageι _ _ _ _ _
  rw [reassoc_of% e₁, Pi.lift_π]
def detDual (k : κ) : HermLB (str a l) :=
  (hermitianTwistingSheaf ℤ (plDim N (l k))).pull (plEmb a l ≫ Pi.π _ k) (toZ_ext _ _)
def plSec (k : κ) (I : Rows N (l k)) : (detDual a l k).B.Sec :=
  secPull (coord ℤ _ (rowsEquiv N (l k) I)) (plEmb a l ≫ Pi.π _ k)
def frameIdx (k : κ) (I : Rows N (l k)) : (detDual a l k).B.ι := fun _ => rowsEquiv N (l k) I
def cxPt (σ : ℤ →+* ℂ) (g : ι → GL (Fin N) ℂ) : CxPts (str a l) σ := ⟨flagPt a l g, toZ_ext _ _⟩
end Part
section Cell
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1)) {A : Type} [CommRing A]
def Below (τ : ι) (i j : Fin N) : Prop := ∃ k, a k = τ ∧ (j : ℕ) < l k ∧ (l k : ℕ) ≤ i
abbrev CellVar : Type := {x : ι × Fin N × Fin N // Below a l x.1 x.2.1 x.2.2}
abbrev CellRing : Type := MvPolynomial (CellVar a l) ℤ
open Classical in

def lowMat (τ : ι) : Matrix (Fin N) (Fin N) (CellRing a l) :=
  Matrix.of fun i j => if h : Below a l τ i j then MvPolynomial.X ⟨(τ, i, j), h⟩ else (1 : Matrix _ _ _) i j
omit [Fintype ι] [Finite κ] in

theorem det_lowMat (τ : ι) : (lowMat a l τ).det = 1 := by
  have h {i j : Fin N} (hij : i ≤ j) : lowMat a l τ i j = (1 : Matrix _ _ _) i j :=
    dif_neg fun ⟨_, _, h₁, h₂⟩ => (h₁.trans_le h₂).not_ge hij
  have ht : (lowMat a l τ).BlockTriangular OrderDual.toDual := fun i j hij =>
    (h (le_of_lt (show i < j from hij))).trans (one_apply_ne (ne_of_lt (show i < j from hij)))
  rw [det_of_lowerTriangular _ ht]
  simp [h le_rfl]
def cellGL (w : ι → Equiv.Perm (Fin N)) (τ : ι) : GL (Fin N) (CellRing a l) :=
  GeneralLinearGroup.mk'' ((lowMat a l τ).submatrix (w τ) id) (by
    rw [det_permute, det_lowMat, mul_one]
    exact (Equiv.Perm.sign (w τ)).isUnit.map (Int.castRingHom _))
def cell (w : ι → Equiv.Perm (Fin N)) : Sp (CellRing a l) ⟶ Part a l := flagPt a l (cellGL a l w)
end Cell
section Full
open GlobalTheory.FlagPoly GlobalTheory.ArInt Formalism.DegreeFormula
variable (ι : Type) [Fintype ι] (N : ℕ)
abbrev Fl : Scheme.{0} := Part (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd
abbrev flStr : Fl ι N ⟶ Sp ℤ := str _ _
abbrev Gr (j : Fin (N + 1)) : Scheme.{0} := Part (id : ι → ι) fun _ => j
def toGr (j : Fin (N + 1)) : Fl ι N ⟶ Gr ι N j :=
  comap Prod.fst Prod.snd id id (fun τ => (τ, j)) fun _ => rfl
variable {ι N}
abbrev FlOmit (x : ι × Fin (N + 1)) : Scheme.{0} :=
  Part (fun y : {y // y ≠ x} => y.1.1) fun y => y.1.2
def forget (x : ι × Fin (N + 1)) : Fl ι N ⟶ FlOmit x :=
  comap Prod.fst Prod.snd _ id Subtype.val fun _ => rfl
def permute (s : ι → ι) : Fl ι N ⟶ Fl ι N :=
  comap Prod.fst Prod.snd Prod.fst s (fun x => (s x.1, x.2)) fun _ => rfl
abbrev flDet (τ : ι) (l : Fin (N + 1)) : HermLB (flStr ι N) := detDual Prod.fst Prod.snd (τ, l)
def grLine (x : ι × Fin N) : HermLB (flStr ι N) :=
  (flDet x.1 x.2.castSucc).tens (flDet x.1 x.2.succ).dual
def grIdx (x : ι × Fin N) (I : Rows N x.2.castSucc) (J : Rows N x.2.succ) : (grLine x).B.ι :=
  (frameIdx Prod.fst Prod.snd (x.1, x.2.castSucc) I, frameIdx Prod.fst Prod.snd (x.1, x.2.succ) J)
variable (ι N)
def IsHh (Φ : Pol ι N →ₗ[ℝ] ℝ) : Prop := IsArFun (grLine (ι := ι) (N := N)) (dimFl ι N) Φ
def HasHh : Prop := ∃ Φ, IsHh ι N Φ
variable {ι N}
def hh (h : HasHh ι N) : Pol ι N →ₗ[ℝ] ℝ := h.choose
def hFl (h : HasHh ι N) (lam : ι → Fin N → ℝ) : ℝ := hh h (linRoot lam ^ (dimFl ι N + 1))
def wtLine (lam : ι → Fin N → ℤ) : HermLB (flStr ι N) := comb grLine fun x => -lam x.1 x.2
end Full
def swapTwo : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
example : flagPt (Prod.fst : Unit × Fin 3 → Unit) Prod.snd (fun _ => swapTwo) ≠ flagPt Prod.fst Prod.snd 1 := fun h => by
  obtain ⟨u, hu⟩ := (flagPt_eq_iff _ _ _ _).1 h ((), 1)
  have := hu ⟨{0}, rfl⟩
  have e : subsetEnum (⟨{0}, rfl⟩ : Set.powersetCard (Fin 2) 1) = fun _ => 0 :=
    funext fun i => Finset.orderEmbOfFin_singleton _ _
  change (Matrix.submatrix (1 : Matrix (Fin 2) (Fin 2) ℤ) (subsetEnum (⟨{0}, rfl⟩ : Set.powersetCard (Fin 2) 1)) (Fin.castLE _)).det =
    u * (Matrix.submatrix !![0, 1; 1, 0] (subsetEnum (⟨{0}, rfl⟩ : Set.powersetCard (Fin 2) 1)) (Fin.castLE _)).det at this
  simp [e, Matrix.one_apply, Fin.ext_iff] at this
example {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (h : gᴴ * g = 1) (l : Fin (N + 1)) : volSq g l = 1 :=
  (volSq_of_orthogonal (d := fun _ => 1) (by simpa using h) l).trans (by simp)
example : Formalism.DegreeFormula.dimFl Unit 2 = 1 ∧ plDim 2 1 = 1 ∧ plDim 2 0 = 0 ∧ plDim 2 2 = 0 := by decide
end GlobalTheory.FlagZ



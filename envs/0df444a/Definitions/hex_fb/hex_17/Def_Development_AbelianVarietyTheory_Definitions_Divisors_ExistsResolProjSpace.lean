-- Prove2me | Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:14.239746+00:00
-- url     : https://prove2.me/theorems/fb171fc4-1132-5857-b18c-b49966e07d05
-- title:
--   Exists Resol Proj Space
-- statement:
--   Definitions and structural lemmas for Exists Resol Proj Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsResolProjSpace.lean

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ed.hex_b1.Thm_GlobalTheory_Adelic_LinSys_ofSec_comb
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_CompHS_Cartier_germ_pow
import Theorems.hex_34.hex_2c.Thm_GlobalTheory_CompHS_Cartier_iSup_nonzeroLocus
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_CompHS_Cartier_incl_lift
import Theorems.hex_1f.hex_5b.Thm_GlobalTheory_CompHS_Cartier_isLB_moving
import Theorems.hex_eb.hex_b8.Thm_GlobalTheory_CompHS_Cartier_mem_nonzeroLocus
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_CompHS_Cartier_nowhereZero_pow
import Theorems.hex_34.hex_f7.Thm_GlobalTheory_CompHS_IsoOver_bijective_pull
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_CompHS_Modif_bijective_pull
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_CompHS_restr_injective_of_dense
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_HermTools_IsFull_finiteDimensional
import Theorems.hex_69.hex_90.Thm_GlobalTheory_HermTools_isConjInv_comap
import Theorems.hex_91.hex_a6.Thm_GlobalTheory_HermTools_isConjInv_ofBasis
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_HermTools_isConjInv_ofGram
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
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
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_11.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_germ_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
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
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
section Frame
variable {V : Type} [AddCommGroup V] [Module F V] [Module (𝓞 F) V]
structure LatFrame (Nm : (F →+* ℂ) → V → ℝ) (M : Submodule (𝓞 F) V) where

  N : ℕ

  n : ℕ

  b : Module.Basis (Fin N) F V

  w : Matrix (Fin N) (Fin n) F

  A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ

  isFrame : CompHt.IsFrame Nm M b w A
namespace LatFrame
variable {Nm : (F →+* ℂ) → V → ℝ} {M : Submodule (𝓞 F) V} (f : LatFrame Nm M)
def gram (σ : F →+* ℂ) : Matrix (Fin f.N) (Fin f.N) ℂ := (f.A σ)⁻¹ᴴ * (f.A σ)⁻¹
theorem posDef_gram (σ : F →+* ℂ) : (f.gram σ).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.2
    (Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det _).2 (f.isFrame.herm σ).isUnit)))
theorem form_gram (σ : F →+* ℂ) (x : Fin f.N → ℂ) :
    star x ⬝ᵥ f.gram σ *ᵥ x = ((frameNorm (f.A σ) x ^ 2 : ℝ) : ℂ) := by
  rw [frameNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), gram, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp [dotProduct, Complex.conj_mul']
def fam : HermFam F V := ofGram f.b f.gram f.posDef_gram
theorem nrm_fam (σ : F →+* ℂ) (x : V) : f.fam.nrm σ x = Nm σ x := by
  rw [← f.isFrame.norm σ x]
  exact (congrArg (fun z : ℂ => Real.sqrt z.re) (f.form_gram σ _)).trans
    (by rw [Complex.ofReal_re]; exact Real.sqrt_sq (Real.sqrt_nonneg _))
theorem isConjInv_fam : f.fam.IsConjInv := isConjInv_ofGram _ _ fun σ i j => by
  let P := f.gram (ComplexEmbedding.conjugate σ) - (f.gram σ).map (starRingEnd ℂ)
  have h₀ : ∀ y, star y ⬝ᵥ P *ᵥ y = 0 := fun y => by
    have e : star y ⬝ᵥ (f.gram σ).map (starRingEnd ℂ) *ᵥ y =
        starRingEnd ℂ (star (star y) ⬝ᵥ f.gram σ *ᵥ star y) := by
      simp [dotProduct, Matrix.mulVec]
    have c := f.isFrame.conj σ (star y)
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_conj] at c
    rw [Matrix.sub_mulVec, dotProduct_sub, e, f.form_gram, f.form_gram, Complex.conj_ofReal, ← c]
    exact sub_self _
  have h₁ : P.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((f.posDef_gram _).1.sub ((f.posDef_gram σ).1.map _ fun _ => rfl)) fun y => (h₀ y).ge
  have := congrFun ((h₁.dotProduct_mulVec_zero_iff (Pi.single j 1)).1 (h₀ _)) i
  simpa [P, sub_eq_zero] using this
include f in

theorem isFull [IsScalarTower (𝓞 F) F V] : IsFull M := by
  refine ⟨f.isFrame.span ▸ Submodule.fg_span (Set.finite_range _), top_le_iff.1 fun x _ => ?_⟩
  have h : f.b.equivFun x ∈ Submodule.span F (Set.range f.w.col) := f.isFrame.full ▸ trivial
  rw [← f.b.equivFun.symm_apply_apply x]
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span f.b.equivFun.symm.toLinearMap h)
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact Submodule.subset_span (f.isFrame.span.le (Submodule.subset_span ⟨k, (f.b.equivFun_symm_apply _).symm⟩))
end LatFrame
end Frame
section Moving
variable {Y : Scheme.{0}} {p : Y ⟶ Sp F} {U : Y.Opens} {D : ℕ} {B : LB Y}
omit [NumberField F] in

theorem restr_pull (hB : B.IsLB) {T : Scheme.{0}} (r : T ⟶ Y) {O O' : T.Opens} (h : O ≤ r ⁻¹ᵁ U) (h' : O' ≤ O)
    (f : H0 p B U) : restr h' (H0.pull r h f) = H0.pull r (h'.trans h) f :=
  ext_germ fun z hz => (exists_chart (LB.isLB_pull hB r) z).imp fun i hi => ⟨hi,
    by
    rw [germ_restr, germ_pull, germ_pull]⟩
def NoBase (hB : B.IsLB) (W : Submodule F (H0 p B ⊤)) (U : Y.Opens) : Prop := ∀ y ∈ U, y ∉ (baseIdeal hB W).support
namespace Modif
variable (M : Modif p U D)
def bd : Closeds M.X := M.opn.compl
def off : M.X.Opens := M.bd.compl
theorem off_eq : M.off = M.σ ⁻¹ᵁ U := Opens.compl_compl _
def pullOff : H0 p B U →ₗ[F] H0 M.str (B.pull M.σ) M.off := H0.pull M.σ M.off_eq.le
def K : CanonLB M.str D := CanonLB.all _ _
variable {hB : B.IsLB} {W : Submodule F (H0 p B ⊤)} (Δ : Cartier ((baseIdeal hB W).comap M.σ))
theorem notMem_support (h : NoBase hB W U) : ∀ z ∈ M.off, z ∉ ((baseIdeal hB W).comap M.σ).support := fun z hz => by
  rw [Scheme.IdealSheafData.support_comap]
  exact h _ (M.off_eq.le hz)
theorem lift_injective [IsReduced Y] (hU : Dense (U : Set Y)) : Function.Injective Δ.lift := fun w w' e => by
  refine Subtype.ext (restr_injective_of_dense le_top hU ((M.bijective_pull hB).1 ?_))
  have := congrArg (fun s => restr (le_top : M.opn ≤ ⊤) (Δ.incl ⊤ s)) e
  simp only [Δ.incl_lift] at this
  exact (pull_restr _ _ _ _).trans ((restr_pull hB _ _ _ _).symm.trans
    (this.trans ((restr_pull hB _ _ _ _).trans (pull_restr _ _ _ _).symm)))
variable {V : Type} [AddCommGroup V] [Module F V] [Module (𝓞 F) V] {Nm : (F →+* ℂ) → V → ℝ} {Lt : Submodule (𝓞 F) V}
  (φ : V ≃ₗ[F] W) (f : LatFrame Nm Lt)
def basisSec (j : Fin f.N) : Δ.moving.Sec := toSec (Δ.lift (φ (f.b j)))
abbrev sys (abelian₂ : ℝ) : HermSys F where
  Y := M.X
  str := M.str
  D := D
  L := Δ.moving
  isLB := Δ.isLB_moving
  N := f.N
  b := M.basisSec Δ φ f
  n := f.n
  w := f.w
  A := f.A
  abelian₂ := abelian₂
theorem ofSec_comb (abelian₂ : ℝ) (u : Fin f.N → F) :
    H0.ofSec M.str ⊤ ((M.sys Δ φ f abelian₂).comb u) = Δ.lift (φ (f.b.equivFun.symm u)) := by
  refine (LinSys.ofSec_comb (M.sys Δ φ f abelian₂).toLinSys ⊤ u).trans ?_
  rw [f.b.equivFun_symm_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]; exact congrArg _ (ofSec_toSec _)
theorem isAlgebraicData [IsReduced Y] (hU : Dense (U : Set Y)) (hc : GeometricallyConnected M.str) (hD : 1 ≤ D)
    (abelian₂ : ℝ) : (M.sys Δ φ f abelian₂).IsAlgebraicData := by
  refine ⟨⟨M.smooth, M.proj, hc, hD⟩, fun u hu => ?_, f.isFrame.full, Δ.iSup_nonzeroLocus ?_⟩
  · have := M.ofSec_comb Δ φ f abelian₂ u
    rw [hu, map_zero] at this
    exact f.b.equivFun.symm.map_eq_zero_iff.1 (φ.map_eq_zero_iff.1
      (M.lift_injective Δ hU (this.symm.trans (map_zero _).symm)))
  · exact (f.b.map φ).span_eq
theorem bd_ne_top (hc : GeometricallyConnected M.str) : M.bd ≠ ⊤ := fun e => by
  have : ConnectedSpace M.X := GeometricallyConnected.connectedSpace_of_subsingleton M.str
  obtain ⟨z, hz⟩ := M.dense.nonempty
  exact (e.ge (Set.mem_univ z)) hz
end Modif
end Moving
section Resol
variable {Y : Scheme.{0}} {p : Y ⟶ Sp F} {Λ : Type} [AddCommGroup Λ] {B : Λ → LB Y}
structure Resol (C : Common B) (U : Y.Opens) (D : ℕ) {a₁ a₂ : Λ} (W₁ : Submodule F (H0 p (B a₁) ⊤))
    (W₂ : Submodule F (H0 p (B a₂) ⊤)) extends Modif p U D where

  Δ₁ : Cartier ((baseIdeal (C.isLB a₁) W₁).comap σ)

  Δ₂ : Cartier ((baseIdeal (C.isLB a₂) W₂).comap σ)
namespace Resol
variable {C : Common B} {U : Y.Opens} {D : ℕ} {a₁ a₂ : Λ} {W₁ : Submodule F (H0 p (B a₁) ⊤)}
  {W₂ : Submodule F (H0 p (B a₂) ⊤)} (R : Resol C U D W₁ W₂)
abbrev pb (a : Λ) : LB R.X := (B a).pull R.σ
abbrev com : Common R.pb := C.pull R.σ
abbrev L : LB R.X := R.Δ₁.moving
abbrev L₂ : LB R.X := R.Δ₂.moving
abbrev A : LB R.X := R.pb (a₂ + D • a₁)
def e : (LB.div R.A (tw R.L₂ R.L D)).Sec :=
  toSec ((R.com.effChart R.Δ₁.isLB R.Δ₂.isLB rfl).mul (H0.ofSec R.str ⊤ R.Δ₂.t) (H0.ofSec R.str ⊤ (R.Δ₁.pow D)))
theorem ger_e (t : R.Δ₂.P.ι × C.J × R.Δ₁.P.ι) (z : R.X) (h₂ : z ∈ R.Δ₂.P.U t.1) (h₁ : z ∈ R.Δ₁.P.U t.2.2) (h) :
    ger z h (R.e.f ((R.com.effChart R.Δ₁.isLB R.Δ₂.isLB rfl).c t)) =
      ger z h₂ (R.Δ₂.t.f t.1) * ger z h₁ (R.Δ₁.t.f t.2.2) ^ D :=
  (ger_toSec _ _ _ _).trans <| ((R.com.effChart R.Δ₁.isLB R.Δ₂.isLB rfl).germ_mul _ _ t z _ h₂ (mem_zpow_U.2 h₁) h).trans
    (congrArg₂ (· * ·) (germ_ofSec _ _ _ _ _) (R.Δ₁.germ_pow _ D _ z _ h₁ _))
theorem off_le_nonzeroLocus_e (h₁ : NoBase (C.isLB a₁) W₁ U) (h₂ : NoBase (C.isLB a₂) W₂ U) :
    R.off ≤ nonzeroLocus R.e := fun z hz => by
  obtain ⟨t, ha, hb, hc⟩ := (R.com.effChart (n := D) R.Δ₁.isLB R.Δ₂.isLB (rfl : a₂ + D • a₁ = _)).cover z
  refine (isUnit_ger_iff _ hc).1 ?_
  rw [R.ger_e t z ha (mem_zpow_U.1 hb)]
  exact ((isUnit_ger_iff _ _).2 ((R.Δ₂.mem_nonzeroLocus z).2 (R.notMem_support h₂ z hz))).mul
    (((isUnit_ger_iff _ _).2 ((R.Δ₁.mem_nonzeroLocus z).2 (R.notMem_support h₁ z hz))).pow D)
abbrev adj (j : ℕ) : LB R.X := tw (tens R.K.bundle R.A) R.L j
def mulPole (j : ℕ) (O : R.X.Opens) :
    H0 R.str (R.adj j) O →ₗ[F] H0 R.str (tens R.K.bundle (R.pb (a₂ + D • a₁ + j • a₁))) O :=
  (R.com.poleChart R.K.isLB R.Δ₁.isLB rfl).mul (H0.ofSec R.str O (R.Δ₁.pow j))
variable {κ : Λ} (ω : H0 R.str (LB.div R.K.bundle (R.pb κ)) R.off)
def mulCan {b s : Λ} (h : κ + b = s) : H0 R.str (R.pb s) R.off →ₗ[F] H0 R.str (tens R.K.bundle (R.pb b)) R.off :=
  (R.com.canChart R.K.isLB h).mul ω
def adjEquiv (hω : NowhereZero ω) (h₁ : NoBase (C.isLB a₁) W₁ U) (j : ℕ) {s : Λ} (h : κ + (a₂ + D • a₁ + j • a₁) = s) :
    H0 R.str (R.pb s) R.off ≃ₗ[F] H0 R.str (R.adj j) R.off :=
  ((R.com.canChart R.K.isLB h).mulEquiv hω).trans ((R.com.poleChart R.K.isLB R.Δ₁.isLB rfl).mulEquiv
    (R.Δ₁.nowhereZero_pow R.str (R.notMem_support h₁) j)).symm
abbrev adjIdx (j : ℕ) (t : R.K.bundle.ι × C.J × R.Δ₁.P.ι) : (R.adj j).ι :=
  twIdx (M := tens R.K.bundle R.A) (L := R.L) j (t.1, R.com.idx _ t.2.1) (R.com.idx a₁ t.2.1, t.2.2)
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module F V₁] [Module (𝓞 F) V₁] [AddCommGroup V₂] [Module F V₂]
  [Module (𝓞 F) V₂] {N₁ : (F →+* ℂ) → V₁ → ℝ} {M₁ : Submodule (𝓞 F) V₁} {N₂ : (F →+* ℂ) → V₂ → ℝ}
  {M₂ : Submodule (𝓞 F) V₂}
def geo [IsReduced Y] (hU : Dense (U : Set Y)) (hc : GeometricallyConnected R.str) (hD : 1 ≤ D)
    (h₁ : NoBase (C.isLB a₁) W₁ U) (h₂ : NoBase (C.isLB a₂) W₂ U) (φ₁ : V₁ ≃ₗ[F] W₁) (φ₂ : V₂ ≃ₗ[F] W₂)
    (f₁ : LatFrame N₁ M₁) (f₂ : LatFrame N₂ M₂) (th : R.L.Sec) (abelian₂ : ℝ) : Geo F where
  toHermSys := R.sys R.Δ₁ φ₁ f₁ abelian₂
  bd := R.bd
  j₀ := 1
  th := secToPow th 1
  geom := ⟨R.isAlgebraicData _ _ _ hU hc hD _, R.bd_ne_top hc⟩
  herm := f₁.isFrame.herm
  conj := f₁.isFrame.conj
  K := R.K
  L₂ := R.L₂
  isLB₂ := R.Δ₂.isLB_moving
  N₂ := f₂.N
  b₂ := R.basisSec R.Δ₂ φ₂ f₂
  n₂ := f₂.n
  w₂ := f₂.w
  A₂ := f₂.A
  alg₂ := R.isAlgebraicData _ _ _ hU hc hD abelian₂
  herm₂ := f₂.isFrame.herm
  conj₂ := f₂.isFrame.conj
  LA := R.A
  isLBA := R.com.isLB _
  e := R.e
  U_le := R.off_le_nonzeroLocus_e h₁ h₂
end Resol
end Resol
section Lattices
structure Consts where

  abelian₂ : ℝ

  beta : ℝ

  LamD : ℝ

  LamT : ℝ

  J : ℝ

  one_le_beta : 1 ≤ beta

  one_le_LamD : 1 ≤ LamD

  one_le_LamT : 1 ≤ LamT
variable {S X : Type} [AddCommGroup S] [Module F S] [Module (𝓞 F) S] [IsScalarTower (𝓞 F) F S] [AddCommGroup X]
  [Module F X] [Module (𝓞 F) X] [IsScalarTower (𝓞 F) F X] (ψ : S →ₗ[F] X) (hψ : Function.Injective ψ) (q : Prop)
open Classical in

def rangeIf : Submodule F X := if q then LinearMap.range ψ else ⊥
omit [NumberField F] [Module (𝓞 F) S] [IsScalarTower (𝓞 F) F S] [Module (𝓞 F) X] [IsScalarTower (𝓞 F) F X] in

theorem rangeIf_le : rangeIf ψ q ≤ LinearMap.range ψ := by
  unfold rangeIf
  split_ifs
  exacts [le_rfl, bot_le]
def invIf : rangeIf ψ q →ₗ[F] S :=
  (LinearEquiv.ofInjective ψ hψ).symm.toLinearMap ∘ₗ Submodule.inclusion (rangeIf_le ψ q)
omit [NumberField F] [Module (𝓞 F) S] [IsScalarTower (𝓞 F) F S] [Module (𝓞 F) X] [IsScalarTower (𝓞 F) F X] in

theorem apply_invIf (x : rangeIf ψ q) : ψ (invIf ψ hψ q x) = x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective ψ hψ).apply_symm_apply ⟨x, rangeIf_le ψ q x.2⟩)
omit [NumberField F] [Module (𝓞 F) S] [IsScalarTower (𝓞 F) F S] [Module (𝓞 F) X] [IsScalarTower (𝓞 F) F X] in

theorem invIf_injective : Function.Injective (invIf ψ hψ q) := fun x y e =>
  Subtype.ext (by rw [← apply_invIf ψ hψ, e, apply_invIf])
def equivIf (hq : q) : rangeIf ψ q ≃ₗ[F] S :=
  LinearEquiv.ofBijective (invIf ψ hψ q) ⟨invIf_injective ψ hψ q, fun s =>
    ⟨⟨ψ s, by rw [rangeIf, if_pos hq]; exact ⟨s, rfl⟩⟩, hψ (apply_invIf _ _ _ _)⟩⟩
variable {Nm : (F →+* ℂ) → S → ℝ} (M : Submodule (𝓞 F) S)
def latIf : Submodule (𝓞 F) (rangeIf ψ q) := M.comap ((invIf ψ hψ q).restrictScalars (𝓞 F))
variable {q M} (h : q → Nonempty (LatFrame Nm M))
include h
theorem isFull_latIf : IsFull (latIf ψ hψ q M) := by
  by_cases hq : q
  · obtain ⟨f⟩ := h hq
    let e := equivIf ψ hψ q hq
    have : latIf ψ hψ q M = M.map (e.symm.toLinearMap.restrictScalars (𝓞 F)) := Submodule.ext fun x =>
      ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨s, hs, ex⟩ => ex ▸ ((e.apply_symm_apply s).symm ▸ hs : e (e.symm s) ∈ M)⟩
    rw [this]
    refine ⟨f.isFull.fg.map _, ?_⟩
    refine (Submodule.span_image e.symm.toLinearMap).trans ?_
    rw [f.isFull.span, Submodule.map_top, LinearEquiv.range]
  · have : Subsingleton (rangeIf ψ q) := by rw [rangeIf, if_neg hq]; infer_instance
    exact ⟨by rw [Subsingleton.elim (latIf ψ hψ q M) ⊥]; exact Submodule.fg_bot, Subsingleton.elim _ _⟩
theorem exists_famIf : ∃ g : HermFam F (rangeIf ψ q), g.IsConjInv ∧ (q → ∀ σ x, g.nrm σ x = Nm σ (invIf ψ hψ q x)) := by
  by_cases hq : q
  · obtain ⟨f⟩ := h hq
    exact ⟨HermTools.comap f.fam _ (invIf_injective ψ hψ q), isConjInv_comap f.isConjInv_fam _ _,
      fun _ σ x => f.nrm_fam σ _⟩
  · have := (isFull_latIf ψ hψ h).finiteDimensional
    exact ⟨ofBasis (Module.finBasis F _), isConjInv_ofBasis _, fun h => absurd h hq⟩
end Lattices
section Data
variable (G : Geo F) (T : ℕ) (hT : G.D + 1 ≤ T) {S : ℕ → Type} [∀ j, AddCommGroup (S j)] [∀ j, Module F (S j)]
  [∀ j, Module (𝓞 F) (S j)] [∀ j, IsScalarTower (𝓞 F) F (S j)] (ψ : ∀ j, S j →ₗ[F] G.Sec j)
  (hψ : ∀ j, Function.Injective (ψ j)) {Nm : ∀ j, (F →+* ℂ) → S j → ℝ} {M : ∀ j, Submodule (𝓞 F) (S j)}
  (hM : ∀ j, j ≤ T → Nonempty (LatFrame (Nm j) (M j))) (hle : ∀ j ≤ T, G.global j ≤ LinearMap.range (ψ j))
  (h0 : LinearMap.range (ψ 0) ≤ G.global 0) (k : Consts)
def dataOf : Data F where
  toGeo := G
  T := T
  le_T := hT
  V j := rangeIf (ψ j) (j ≤ T)
  global_le j hj := by rw [rangeIf, if_pos hj]; exact hle j hj
  V_zero := by rw [rangeIf, if_pos T.zero_le]; exact le_antisymm h0 (hle 0 T.zero_le)
  M j := latIf (ψ j) (hψ j) _ (M j)
  full j := isFull_latIf _ _ (hM j)
  nm j := (exists_famIf _ (hψ j) (hM j)).choose
  conjInv j := (exists_famIf _ (hψ j) (hM j)).choose_spec.1
  beta := k.beta
  LamD := k.LamD
  LamT := k.LamT
  J := k.J
  one_le_beta := k.one_le_beta
  one_le_LamD := k.one_le_LamD
  one_le_LamT := k.one_le_LamT
def dataEquiv {j : ℕ} (hj : j ≤ T) : S j ≃ₗ[F] (dataOf G T hT ψ hψ hM hle h0 k).V j := (equivIf (ψ j) (hψ j) _ hj).symm
end Data
example : ∃ f : LatFrame (fun (σ : F →+* ℂ) (x : Fin 2 → F) => frameNorm 1 fun j => σ (x j))
    (Submodule.span (𝓞 F) (Set.range (Pi.basisFun F (Fin 2)))), f.N = 2 :=
  ⟨⟨2, 2, Pi.basisFun F _, 1, fun _ => 1, congrArg (fun v => Submodule.span _ (Set.range v))
    (funext fun k => by simp [Matrix.one_apply]), (Proj.isAlgebraicData F 1 le_rfl).spans,
    by simp, fun σ x => by simp [frameNorm], fun _ _ => rfl⟩, rfl⟩
end GlobalTheory.CompHS



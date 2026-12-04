-- Prove2me | Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:52:14.695054+00:00
-- url     : https://prove2.me/theorems/12eb3a73-6eee-55ab-8112-d9c26b1c7e80
-- title:
--   Finrank Riemann Roch Nsmul Hyperplane
-- statement:
--   Definitions and structural lemmas for Finrank Riemann Roch Nsmul Hyperplane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_Cartier_CartierDiv_eff_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_2f.hex_f3.Thm_GlobalTheory_Cartier_Presents_generatesAt_rat_iff
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_82.hex_3c.Thm_GlobalTheory_Cartier_Presents_vanishesAt_rat_iff
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_Cartier_toPic_principal
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_e5.hex_1e.Thm_GlobalTheory_DiffVanish_exists_polynomial_chi
import Theorems.hex_81.hex_0d.Thm_GlobalTheory_DiffVanish_exists_polynomial_int
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_DiffVanish_form_apply
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4f.hex_9d.Thm_GlobalTheory_DiffVanish_multiDiff_eq
import Theorems.hex_99.hex_6a.Thm_GlobalTheory_FieldChangeInter_hdim_pull
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_84.hex_62.Thm_GlobalTheory_InterModel_interNumRed_eq_interNumOn
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_04.hex_a7.Thm_GlobalTheory_IsBig_of_cls_eq_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_51.hex_33.Thm_GlobalTheory_PositivityModel_genericPoint_mem
import Theorems.hex_95.hex_e4.Thm_GlobalTheory_ProjCoh_chi_sheafO
import Theorems.hex_05.hex_00.Thm_GlobalTheory_ProjCoh_chi_sheafO_eq_eval
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_ProjCoh_finrank_coh_top
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f3.hex_e4.Thm_GlobalTheory_ProjVar_Var_eff_add
import Theorems.hex_6b.hex_c6.Thm_GlobalTheory_ProjVar_Var_properCl_iff
import Theorems.hex_8c.hex_e3.Thm_GlobalTheory_ProjVar_proj_dim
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
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_2a.hex_86.Thm_GlobalTheory_diffVanish_chiPic_of_isProjOver
import Theorems.hex_6b.hex_49.Thm_GlobalTheory_finite_coh_of_isProjOver
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_hdim_zero
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_isAffineHom_diagonal_of_isSeparated
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_isAffineOpen_finset_biInf
import Theorems.hex_ce.hex_97.Thm_GlobalTheory_isBig_pow_iff
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_43.hex_82.Thm_GlobalTheory_multiDiff_comap
import Theorems.hex_ea.hex_ed.Thm_GlobalTheory_nonempty_twist_iso_of_cls_eq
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
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
namespace GlobalTheory.ProjVar
namespace Var
variable {F : Type} [Field F] (Y : Var F)
instance isNoetherian_X : AlgebraicGeometry.IsNoetherian Y.X :=
  isNoetherian_of_isProjOver Y.isProjOver
def sheaf (Δ : Y.Dv) : Y.X.Modules := twist (structureModule Y.X) (Y.lb Δ)
instance isFiniteQC_sheaf (Δ : Y.Dv) : IsFiniteQC (Y.sheaf Δ) :=
  Twist.isFiniteQC_twist (isLB_toLB Δ)
abbrev H (i : ℕ) (Δ : Y.Dv) : Type := coh (Y.sheaf Δ) i
def hdim (i : ℕ) (Δ : Y.Dv) : ℕ := GlobalTheory.hdim F (Y.sheaf Δ) i
def chi (Δ : Y.Dv) : ℤ := GlobalTheory.chi F (Y.sheaf Δ)
instance finite_H (i : ℕ) (Δ : Y.Dv) : FiniteDimensional F (Y.H i Δ) :=
  finite_coh_of_isProjOver Y.algebraMap_Γ _ Y.isProjOver i
def hZeroEquiv (Δ : Y.Dv) : Y.H 0 Δ ≃ₗ[F] Y.H0 Δ := cohEquiv (presents_toLB Δ)
theorem hdim_zero (Δ : Y.Dv) : Y.hdim 0 Δ = Module.finrank F (Y.H0 Δ) :=
  (Y.hZeroEquiv Δ).finrank_eq
variable {Y} in

theorem hdim_eq_of_toPic_eq {Δ : Y.Dv} {L : LB Y.X} (hL : L.IsLB) (e : toPic Δ = cls L hL) (i : ℕ) :
    Y.hdim i Δ = GlobalTheory.hdim F (twist (structureModule Y.X) L) i :=
  (nonempty_twist_iso_of_cls_eq _ (isLB_toLB Δ) hL e).elim (hdim_congr F i)
def stdOpen (j : Fin (Y.N + 1)) : Y.X.Opens := Y.ι ⁻¹ᵁ ProjSpace.chart F Y.N j
theorem isAffineOpen_stdOpen (j : Fin (Y.N + 1)) : IsAffineOpen (Y.stdOpen j) :=
  (ProjSpace.isAffineOpen_chart F Y.N j).preimage _
theorem iSup_stdOpen : ⨆ j, Y.stdOpen j = ⊤ := eq_top_iff.2 fun y _ =>
  have ⟨j, hj⟩ := ProjSpace.exists_mem_chart F Y.N (Y.ι y)
  Opens.mem_iSup.2 ⟨j, hj⟩
theorem isAffineOpen_biInf_stdOpen (s : Finset (Fin (Y.N + 1))) (hs : s.Nonempty) :
    IsAffineOpen (⨅ j ∈ s, Y.stdOpen j) :=
  have := isAffineHom_diagonal_of_isSeparated Y.str
  isAffineOpen_finset_biInf Y.isAffineOpen_stdOpen s hs
def cechCx (Δ : Y.Dv) : CochainComplex (ModuleCat.{0} F) ℕ := cech F (Y.sheaf Δ) ⊤ Y.stdOpen
def cechEquiv (i : ℕ) (Δ : Y.Dv) : (Y.cechCx Δ).homology i ≃ₗ[F] Y.H i Δ :=
  cechHEquivCoh F Y.iSup_stdOpen Y.isAffineOpen_biInf_stdOpen (Y.sheaf Δ) i
def inter (Δ : Fin Y.dim → Y.Dv) : ℤ := interNum F (structureModule Y.X) fun i => Y.lb (Δ i)
theorem inter_eq_multiDiff (Δ : Fin Y.dim → Y.Dv) : Y.inter Δ = multiDiff Δ Y.chi 0 := by
  have e := congrFun (multiDiff_comap toPic Δ (chiPic F (structureModule Y.X))) 0
  rw [Function.comp_apply, map_zero] at e
  exact (interNum_eq_multiDiff F _ fun i => isLB_toLB (Δ i)).trans e.symm
theorem inter_const (Δ : Y.Dv) : Y.inter (fun _ => Δ) = topSelfIntersection F (Y.lb Δ) Y.dim := rfl
theorem diffVanish_chi : DiffVanish (Y.dim + 1) Y.chi :=
  (diffVanish_chiPic_of_isProjOver Y.algebraMap_Γ (structureModule Y.X) Y.isProjOver
    (by rw [suppDim_structureModule, Y.topologicalKrullDim_eq])).comap toPic
def interForm : MultilinearMap ℤ (fun _ : Fin Y.dim => Y.Dv) ℤ := Y.diffVanish_chi.form
@[simp] theorem interForm_apply (Δ : Fin Y.dim → Y.Dv) : Y.interForm Δ = Y.inter Δ :=
  (Y.diffVanish_chi.form_apply Δ 0).trans (Y.inter_eq_multiDiff Δ).symm
theorem inter_zsmul (n : Fin Y.dim → ℤ) (Δ : Fin Y.dim → Y.Dv) :
    Y.inter (fun i => n i • Δ i) = (∏ i, n i) * Y.inter Δ := by
  simp only [← interForm_apply, MultilinearMap.map_smul_univ, smul_eq_mul]
theorem exists_polynomial_chi (A Δ : Y.Dv) : ∃ p : Polynomial ℚ, p.natDegree ≤ Y.dim ∧
    (∀ n : ℤ, p.eval (n : ℚ) = Y.chi (A + n • Δ)) ∧
      p.coeff Y.dim = (Y.dim.factorial : ℚ)⁻¹ * Y.inter fun _ => Δ := by
  obtain ⟨p, h₁, h₂, h₃⟩ := Y.diffVanish_chi.exists_polynomial_int ℚ Δ A
  exact ⟨p, h₁, h₂, by rw [h₃, inter_eq_multiDiff, Y.diffVanish_chi.multiDiff_eq _ A 0]⟩
def sheafOn (Z : Y.Cl) (Δ : Y.Dv) : Y.X.Modules :=
  twist ((Scheme.Modules.pushforward (redι Z)).obj (structureModule _)) (Y.lb Δ)
def chiOn (Z : Y.Cl) (Δ : Y.Dv) : ℤ := GlobalTheory.chi F (Y.sheafOn Z Δ)
def interOn (Z : Y.Cl) {d : ℕ} (Δ : Fin d → Y.Dv) : ℤ := interNumRed F Z fun i => Y.lb (Δ i)
def IsCurve (Z : Y.Cl) : Prop :=
  IsIrreducible (Z : Set Y.X) ∧ topologicalKrullDim (Z : Set Y.X) = 1
def deg (C : Y.Cl) (Δ : Y.Dv) : ℤ := interNumRed F C ![Y.lb Δ]
theorem interOn_top_eq_interNum {d : ℕ} (Δ : Fin d → Y.Dv) :
    Y.interOn ⊤ Δ = interNum F (structureModule Y.X) fun i => Y.lb (Δ i) := by
  rw [interOn, InterModel.interNumRed_eq_interNumOn F (𝟙 _) ⊤ (by simp), interNumOn_id]
theorem isCurve_iff (Z : Y.Cl) : Y.IsCurve Z ↔ IsCompleteCurve F Z := (Y.isCompleteCurve_iff Z).symm
theorem isCurve_top (h : Y.dim = 1) : Y.IsCurve ⊤ :=
  ⟨IrreducibleSpace.isIrreducible_univ _,
    (topologicalKrullDim_eq_of_isEmbedding Topology.IsEmbedding.id Set.range_id).trans
      (Y.topologicalKrullDim_eq.trans (by rw [h]; rfl))⟩
variable {Y} in

theorem IsCurve.eq_top (h : Y.dim = 1) {C : Y.Cl} (hC : Y.IsCurve C) : C = ⊤ :=
  not_not.1 fun hn => (Y.properCl_iff C).1 hn (PositivityModel.genericPoint_mem
    (Y.topologicalKrullDim_eq.trans (by rw [h]; rfl)) ((Y.isCurve_iff C).1 hC))
theorem deg_eq_interOn (C : Y.Cl) (Δ : Y.Dv) : Y.deg C Δ = Y.interOn C ![Δ] :=
  congrArg (interNumRed F C) (funext fun i => by fin_cases i; rfl)
theorem deg_top (h : Y.dim = 1) (Δ : Y.Dv) : Y.deg ⊤ Δ = Y.inter fun _ => Δ := by
  rw [deg_eq_interOn, interOn_top_eq_interNum, inter_const, h]
  exact congrArg _ (funext fun i => by fin_cases i; rfl)
variable {Y}
theorem deg_principal (C : Y.Cl) (g : Y.Fnˣ) : Y.deg C (principal g) = 0 :=
  interNumRed_one_eq_zero (isLB_toLB _) (toPic_principal g) C
@[simp] theorem deg_zero (C : Y.Cl) : Y.deg C 0 = 0 := deg_principal C 1
namespace IsCurve
variable {C : Y.Cl} (hC : Y.IsCurve C)
include hC
theorem deg_add (A B : Y.Dv) : Y.deg C (A + B) = Y.deg C A + Y.deg C B :=
  ((Y.isCurve_iff C).1 hC).interNumRed_of_cls_eq_add Y.isAmple_projective_O_one (isLB_toLB _) (isLB_toLB A)
    (isLB_toLB B) (map_add toPic A B)
def degHom : Y.Dv →+ ℤ := AddMonoidHom.mk' (Y.deg C) hC.deg_add
theorem deg_zsmul (n : ℤ) (Δ : Y.Dv) : Y.deg C (n • Δ) = n * Y.deg C Δ := map_zsmul hC.degHom n Δ
theorem deg_nonneg_of_generatesAt {Δ : Y.Dv} {f : Y.Fn} (hf : f ∈ Y.H0 Δ) {x : Y.X} (hx : x ∈ C)
    (h : Δ.GeneratesAt x f) :
    0 ≤ Y.deg C Δ ∧ ((∃ y ∈ C, Δ.VanishesAt y f) → 0 < Y.deg C Δ) := by
  have e := rat_sec (⟨f, hf⟩ : Y.H0 Δ)
  have H := ((Y.isCurve_iff C).1 hC).interNumRed_nonneg_of_sec Y.isAmple_projective_O_one (isLB_toLB Δ)
    (sec ⟨f, hf⟩) hx (((presents_toLB Δ).generatesAt_rat_iff _).1 (e.symm ▸ h))
  exact ⟨H.1, fun ⟨y, hy, hy'⟩ =>
    H.2 ⟨y, hy, ((presents_toLB Δ).vanishesAt_rat_iff _).1 (e.symm ▸ hy')⟩⟩
end IsCurve
variable (Y) in

def nef (Δ : Y.Dv) : Prop := IsNef F (Y.lb Δ)
variable (Y) in

def big (Δ : Y.Dv) : Prop := IsBig F (Y.lb Δ)
variable (Y) in

def ample (Δ : Y.Dv) : Prop := IsAmpleLB (Y.lb Δ)
variable {Δ A B : Y.Dv} {L : LB Y.X}
theorem nef_iff : Y.nef Δ ↔ ∀ C, Y.IsCurve C → 0 ≤ Y.deg C Δ :=
  ⟨fun h C hC => h.2 C ((Y.isCurve_iff C).1 hC),
    fun h => ⟨isLB_toLB Δ, fun C hC => h C ((Y.isCurve_iff C).2 hC)⟩⟩
theorem finrank_riemannRoch_nsmul (Δ : Y.Dv) (n : ℕ) :
    Module.finrank F (Y.H0 (n • Δ)) = lbH0 F (lbPow (Y.lb Δ) n) :=
  (Y.hdim_zero _).symm.trans (hdim_eq_of_toPic_eq (isLB_lbPow (isLB_toLB Δ) n)
    (by rw [cls_lbPow (isLB_toLB Δ), map_nsmul, toPic_apply]) 0)
theorem big_iff : Y.big Δ ↔ ∃ c : ℝ, 0 < c ∧
    ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ Y.dim ≤ Module.finrank F (Y.H0 (n • Δ)) := by
  simp only [finrank_riemannRoch_nsmul]
  exact (isBig_iff Y.algebraMap_Γ Y.isProjOver Y.topologicalKrullDim_eq).trans
    (and_iff_right (isLB_toLB Δ))
theorem big_iff_of_toPic_eq (hL : L.IsLB) (e : toPic Δ = cls L hL) : Y.big Δ ↔ IsBig F L :=
  ⟨fun h => h.of_cls_eq hL e.symm, fun h => h.of_cls_eq (isLB_toLB Δ) e⟩
variable (Y) in

theorem nef_zero : Y.nef 0 := nef_iff.2 fun C _ => (deg_zero C).ge
theorem bpf.nef {V : Set Y.Fn} (h : Y.bpf Δ V) : Y.nef Δ := nef_iff.2 fun _ hC => by
  obtain ⟨x, hx⟩ := hC.1.nonempty
  obtain ⟨f, hf, hfx⟩ := h.2 x
  exact (hC.deg_nonneg_of_generatesAt (h.mem f hf) hx hfx).1
theorem nef_iff_of_dim_eq_one (h : Y.dim = 1) : Y.nef Δ ↔ 0 ≤ Y.inter fun _ => Δ := by
  rw [nef_iff, ← Y.deg_top h]
  exact ⟨fun H => H _ (Y.isCurve_top h), fun H C hC => hC.eq_top h ▸ H⟩
theorem ample.nef (h : Y.ample A) : Y.nef A := IsAmpleLB.isNef h
theorem hasNonzeroSec_iff : HasNonzeroSec (Y.lb Δ) ↔ Y.H0 Δ ≠ ⊥ :=
  hasNonzeroSec_iff_nontrivial.trans
    ((Y.hZeroEquiv Δ).toEquiv.nontrivial_congr.trans Submodule.nontrivial_iff_ne_bot)
theorem big.isBig_add_of_riemannRoch_ne_bot (hA : Y.big A) (hB : Y.H0 B ≠ ⊥) : Y.big (A + B) :=
  IsBig.of_cls_eq_add Y.algebraMap_Γ Y.isProjOver hA (isLB_toLB B) (hasNonzeroSec_iff.2 hB)
    (isLB_toLB _) (map_add toPic A B)
theorem big.add_eff (hA : Y.big A) (hB : Y.Eff B) : Y.big (A + B) :=
  hA.isBig_add_of_riemannRoch_ne_bot ((Submodule.ne_bot_iff _).2 ⟨1, eff_iff_one_mem.1 hB, one_ne_zero⟩)
theorem big_nsmul_iff {n : ℕ} (hn : 1 ≤ n) : Y.big (n • Δ) ↔ Y.big Δ :=
  (big_iff_of_toPic_eq (isLB_lbPow (isLB_toLB Δ) n)
    (by rw [cls_lbPow (isLB_toLB Δ), map_nsmul, toPic_apply])).trans
      (isBig_pow_iff Y.algebraMap_Γ Y.isProjOver (isLB_toLB Δ) hn)
theorem not_big_zero (h : 1 ≤ Y.dim) : ¬ Y.big 0 := fun hb => by
  obtain ⟨c, hc, hn⟩ := big_iff.1 hb
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ Y.dim) atTop atTop :=
    ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨n, h₁, h₂⟩ :=
    (hn.and_eventually (ht.eventually_gt_atTop (Module.finrank F (Y.H0 0)))).exists
  rw [nsmul_zero] at h₁
  exact h₂.not_ge h₁
end Var
section Proj
open ProjSpace
variable (F : Type) [Field F] (n : ℕ)
theorem hdim_zsmul_projHyp (i : ℕ) (m : ℤ) :
    (proj F n).hdim i (m • projHyp F n) = GlobalTheory.hdim F (ProjCoh.sheafO F n m) i := by
  have := Geo.Tor.isProper_str F n
  have H : IsPullback (proj F n).ι (proj F n).str (PSpace.str F n)
      (Spec.map (CommRingCat.ofHom (algebraMap F F))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ from Spec.map_id _]
    exact IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have hm := Twist.isLB_lbZPow (O1_isLB F n) m
  have h := FieldChangeInter.hdim_pull (f := PSpace.str F n) H hm i
  refine (Var.hdim_eq_of_toPic_eq (LB.isLB_pull hm _) ?_ i).trans (h.trans ?_)
  · refine Eq.trans ?_ (cls_pull hm _ _).symm
    rw [map_zsmul, cls_lbZPow (O1_isLB F n), map_zsmul]
    exact congrArg _ (((proj F n).presents_hyp _).toPic_eq.trans (cls_pull (O1_isLB F n) _ _))
  · rw [← projSys.algebraΓ_eq]
theorem chi_zsmul_projHyp (m : ℤ) : (proj F n).chi (m • projHyp F n) = Ring.choose (m + n) n :=
  (finsum_congr fun i => congrArg (fun a : ℕ => (-1 : ℤ) ^ i * a)
    (hdim_zsmul_projHyp F n i m)).trans (ProjCoh.chi_sheafO F n m)
theorem finrank_riemannRoch_nsmul_hyperplane (m : ℕ) :
    Module.finrank F ((proj F n).H0 (m • projHyp F n)) = (m + n).choose n := by
  rw [← Var.hdim_zero, ← natCast_zsmul, hdim_zsmul_projHyp]
  exact sectionDim_twistingSheaf_pow F n m
theorem hdim_top_zsmul_projHyp (hn : 1 ≤ n) (m : ℤ) :
    (proj F n).hdim n (m • projHyp F n) = (-m - 1).toNat.choose n :=
  (hdim_zsmul_projHyp F n n m).trans (ProjCoh.finrank_coh_top F hn m)
theorem inter_projHyp : (proj F n).inter (fun _ => projHyp F n) = 1 := by
  obtain ⟨p, -, h₂, h₃⟩ := (proj F n).exists_polynomial_chi 0 (projHyp F n)
  have e : p = Polynomial.preHilbertPoly ℚ n 0 :=
    Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun m : ℤ => (m : ℚ)) Int.cast_injective fun m => by
        rw [Set.mem_setOf_eq, h₂, zero_add, chi_zsmul_projHyp, ← ProjCoh.chi_sheafO F,
          ProjCoh.chi_sheafO_eq_eval])
  replace h₃ : p.coeff n = (n.factorial : ℚ)⁻¹ * (proj F n).inter fun _ => projHyp F n := h₃
  rw [e, Polynomial.coeff_preHilbertPoly_self, eq_comm,
    mul_eq_left₀ (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero))] at h₃
  exact_mod_cast h₃
theorem inter_zsmul_projHyp (d : Fin n → ℤ) :
    (proj F n).inter (fun i => d i • projHyp F n) = ∏ i, d i :=
  ((proj F n).inter_zsmul d fun _ => projHyp F n).trans (by rw [inter_projHyp]; exact mul_one _)
theorem big_projHyp : (proj F n).big (projHyp F n) := by
  refine Var.big_iff.2 ⟨(n.factorial : ℝ)⁻¹, by positivity, Frequently.of_forall fun m => ?_⟩
  rw [finrank_riemannRoch_nsmul_hyperplane, ← div_eq_inv_mul, proj_dim]
  refine le_trans ?_ (Nat.pow_le_choose n (m + n))
  gcongr
  omega
theorem deg_projHyp_line : (proj F 1).deg ⊤ (projHyp F 1) = 1 :=
  ((proj F 1).deg_top rfl _).trans (inter_projHyp F 1)
theorem deg_zsmul_projHyp_line (m : ℤ) : (proj F 1).deg ⊤ (m • projHyp F 1) = m := by
  rw [((proj F 1).isCurve_top rfl).deg_zsmul, deg_projHyp_line, mul_one]
theorem nef_zsmul_projHyp_line (m : ℤ) : (proj F 1).nef (m • projHyp F 1) ↔ 0 ≤ m := by
  rw [Var.nef_iff_of_dim_eq_one rfl, ← (proj F 1).deg_top rfl, deg_zsmul_projHyp_line]
theorem big_zsmul_projHyp (hn : 1 ≤ n) (m : ℤ) : (proj F n).big (m • projHyp F n) ↔ 0 < m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k := ⟨m.natAbs, by omega⟩
    have he : (proj F n).Eff (k • projHyp F n) := by
      clear h hm
      induction k with
      | zero => rw [zero_nsmul]; exact Var.eff_zero _
      | succ k ih => rw [succ_nsmul]; exact Var.eff_add _ _ _ ih (Var.eff_hyp _ _)
    have := h.add_eff he
    rw [neg_zsmul, natCast_zsmul, neg_add_cancel] at this
    exact Var.not_big_zero hn this
  · lift m to ℕ using h.le
    rw [natCast_zsmul]
    exact (Var.big_nsmul_iff (by omega)).2 (big_projHyp F n)
example : (proj F 1).hdim 1 ((-2 : ℤ) • projHyp F 1) = 1 ∧
    (proj F 1).hdim 1 ((-1 : ℤ) • projHyp F 1) = 0 ∧
    (proj F 1).chi ((-2 : ℤ) • projHyp F 1) = -1 :=
  ⟨hdim_top_zsmul_projHyp F 1 le_rfl _, hdim_top_zsmul_projHyp F 1 le_rfl _,
    (chi_zsmul_projHyp F 1 _).trans (by simp)⟩
example : (proj F 2).inter (fun i => (![2, 3] : Fin 2 → ℤ) i • projHyp F 2) = 6 :=
  (inter_zsmul_projHyp F 2 _).trans (by simp [Fin.prod_univ_two])
example : ¬ (proj F 1).nef ((-1 : ℤ) • projHyp F 1) ∧ ¬ (proj F 1).big ((-1 : ℤ) • projHyp F 1) ∧
    (proj F 1).nef 0 ∧ ¬ (proj F 1).big 0 :=
  ⟨by rw [nef_zsmul_projHyp_line]; omega, by rw [big_zsmul_projHyp F 1 le_rfl]; omega,
    Var.nef_zero _, Var.not_big_zero le_rfl⟩
end Proj
end GlobalTheory.ProjVar



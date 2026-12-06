-- Prove2me | Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:51.182822+00:00
-- url     : https://prove2.me/theorems/fa0c2351-1a46-527a-b342-c588b96b7459
-- title:
--   Is Smooth Herm Comb Line
-- statement:
--   Definitions and structural lemmas for Is Smooth Herm Comb Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothHermCombLine.lean

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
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
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_20.hex_1a.Thm_GlobalTheory_TwistTop_Refines_logNorm
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_83.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_tensor
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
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
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine IsSmoothHerm IsHorizontal divSupp multAt geoNum charOf ptsIntegral
  IsIntersectionFamily IntersectionSystem)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
open GlobalTheory.CompanionTheory.MPDict
namespace GlobalTheory.CompanionTheory.MixZ
section Line
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem zpow_sum_eq_prod {α : Type} (s : Finset α) {x : ℝ} (hx : x ≠ 0) (f : α → ℤ) :
    x ^ (∑ o ∈ s, f o) = ∏ o ∈ s, x ^ f o := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]
open Classical in

def combLine {κ : Type} [Fintype κ] (A : κ → HermLine ι) (a : κ → ℤ) : HermLine ι where
  a := ∑ o, a o • (A o).a
  h z := if ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 then ∏ o, (A o).h z ^ a o else 0
  pos z hz := by
    rw [if_pos hz]
    exact Finset.prod_pos fun o _ => zpow_pos ((A o).pos z hz) _
  smul c z hc := by
    have hn : ∀ k, ‖c k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (hc k)
    have e : ∀ k, ‖c k‖ ^ (∑ o, a o • (A o).a) k = ∏ o, (‖c k‖ ^ (A o).a k) ^ a o := fun k => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [zpow_sum_eq_prod _ (hn k)]
      exact Finset.prod_congr rfl fun o _ => by rw [mul_comm, zpow_mul]
    have hz : (∀ k, ∃ i, c k * z ⟨k, i⟩ ≠ 0) ↔ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 :=
      forall_congr' fun k => exists_congr fun i => by simp [hc k]
    by_cases h : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0
    · rw [if_pos (hz.2 h), if_pos h]
      simp only [e, (A _).smul c z hc, mul_zpow, Finset.prod_mul_distrib]
      rw [Finset.prod_comm]
      simp only [Finset.prod_zpow]
    · rw [if_neg (fun h' => h (hz.1 h')), if_neg h, mul_zero]
end Line
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
abbrev Pol (n : Fin (m + 1) → ℕ) := MRing (Bk n)
def dehomog (c : ∀ k, Bk n k) : Pol n →+* Γ(MP ℤ m n, mchart c) :=
  eval₂Hom (Int.castRingHom _) fun q => resG _ (mchart_le c q.1) (pullRatio (prB n q.1) _ (c q.1) le_rfl q.2)
def RepBy (M : HermLB (mpStr ℤ m n)) (A : HermLine (Bk n))
    (u : ∀ (i : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U i ⊓ mchart c)ˣ) : Prop :=
  (∀ i j c,
    Semi.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ M.B.U j ⊓ mchart c) (u j c) =
      Semi.res (inf_le_left : M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ M.B.U i ⊓ M.B.U j) (M.B.g i j) *
        Semi.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ M.B.U i ⊓ mchart c) (u i c)) ∧
  (∀ i c c',
    Semi.res (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
        M.B.U i ⊓ (mchart c ⊓ mchart c') ≤ M.B.U i ⊓ mchart c) (u i c) =
      Semi.res (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
        M.B.U i ⊓ (mchart c ⊓ mchart c') ≤ M.B.U i ⊓ mchart c') (u i c') *
      ∏ k, blockUnit (c k) (c' k) (fun _ hx =>
        ⟨mchart_le c k hx.2.1, mchart_le c' k hx.2.2⟩ :
          M.B.U i ⊓ (mchart c ⊓ mchart c') ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c k) ⊓ chart ℤ (n k) (c' k))) ^ A.a k) ∧
  ∀ (i : M.B.ι) (c : ∀ k, Bk n k) (y : CxPts (mpStr ℤ m n) σ₀) (z : (Σ k, Bk n k) → ℂ), IsUnder y z →
    y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c) →
    A.h z = (∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k) *
      ‖CxPts.ev (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c) (u i c : Γ(MP ℤ m n, M.B.U i ⊓ mchart c)) y‖ *
        Real.exp ((M.φ σ₀).φ i y / 2)
section Rat
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ MP ℤ m n)
def fnAt (c : ∀ k, Bk n k) (h : genericPoint X ∈ i ⁻¹ᵁ mchart c) (s : Pol n) : X.functionField :=
  fnOf _ h (i.app _ (dehomog c s))
variable {i}
def RatOf (M : HermLB (mpStr ℤ m n)) (A : HermLine (Bk n)) (r : (M.restr i).B.ι → X.functionFieldˣ) (f g : Pol n) : Prop :=
  ∃ u, RepBy M A u ∧ ∀ (b : M.B.ι) (c : ∀ k, Bk n k) (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c)
    (hb : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b ⊓ mchart c)),
    fnOf _ hb (i.app _ (u b c).val) * (r fun _ => b : X.functionField) * fnAt i c hc g = fnAt i c hc f
end Rat
def cycVal (II : IntersectionSystem) (A : HermLine (Bk n)) (d : ℕ) (W : Ideal (Pol n)) : ℝ := by
  classical
  exact if IsHorizontal W then II (Fin (m + 1)) (Bk n) W d (fun _ => A)
    else (geoNum d W (fun _ => A.a) : ℝ) * Real.log (charOf W)
open ReciprocityTheory.ChartRestriction.G.Geo (pot IsMultiProjPrime IsFullIntersectionSystem)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK (ResKStatement)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (RatRStatement)
def ExistsRead : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)), GlobalTheory.ArithmeticHeightTower.IsTwB M →
  ∃ A : HermLine (Bk n), IsSmoothHerm A ∧ IsHermRep M A ∧ ∀ z, (¬ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A.h z = 0
def ReadComb : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (κ : Type) [Fintype κ] (M : κ → HermLB (mpStr ℤ m n))
  (A : κ → HermLine (Bk n)), (∀ o, IsHermRep (M o) (A o)) → ∀ a : κ → ℤ, IsHermRep (comb M a) (combLine A a)
def PtDict : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (Z : Scheme.{0}) [IsIntegral Z] (j : Z ⟶ MP ℤ m n)
  [IsClosedImmersion j] (d : ℕ), topologicalKrullDim Z = d →
    IsMultiProjPrime (ptIdeal (j (genericPoint Z))) ∧
    (IsHorizontal (ptIdeal (j (genericPoint Z))) ↔ CharZero Γ(Z, ⊤)) ∧
    (IsHorizontal (ptIdeal (j (genericPoint Z))) → ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar (ptIdeal (j (genericPoint Z))) d) ∧
    (¬ IsHorizontal (ptIdeal (j (genericPoint Z))) → (charOf (ptIdeal (j (genericPoint Z)))).Prime ∧
      ((charOf (ptIdeal (j (genericPoint Z))) : ℕ) : Γ(Z, ⊤)) = 0)
def CodimOne : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp ℤ) (D : ℕ), GlobalTheory.IsArithVar p D → ∀ z : X,
  Order.coheight z = 1 → topologicalKrullDim (closure ({z} : Set X)) = (D : ℕ)
def ExistsRat : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)) (A : HermLine (Bk n)) (_ : IsHermRep M A)
  (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (r : (M.restr i).B.ι → X.functionFieldˣ),
    IsRatSec (M.restr i).B r → ∃ f g : Pol n, IsRatSectionOn (ptIdeal (i (genericPoint X))) A f g ∧ RatOf M A r f g
def CycleOfRat : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)) (A : HermLine (Bk n)) (_ : IsHermRep M A)
  (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ),
    GlobalTheory.IsArithVar (i ≫ mpStr ℤ m n) D → ∀ (r : (M.restr i).B.ι → X.functionFieldˣ) (hr : IsRatSec (M.restr i).B r)
    (f g : Pol n), IsRatSectionOn (ptIdeal (i (genericPoint X))) A f g → RatOf M A r f g → ∀ u : Ideal (Pol n) → ℝ,
      ∑ᶠ z, (((M.restr i).div hr).mult z : ℝ) * u (ptIdeal (i z)) =
        (∑ᶠ W ∈ divSupp (ptIdeal (i (genericPoint X))) f,
          (multAt (ptIdeal (i (genericPoint X)) ⊔ Ideal.span {f}) W : ℝ) * u W) -
        ∑ᶠ W ∈ divSupp (ptIdeal (i (genericPoint X))) g,
          (multAt (ptIdeal (i (genericPoint X)) ⊔ Ideal.span {g}) W : ℝ) * u W
def ArchIntEq : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (N M : HermLB (mpStr ℤ m n)) (B A : HermLine (Bk n))
  (_ : IsHermRep N B) (_ : IsHermRep M A) (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ),
    GlobalTheory.IsArithVar (i ≫ mpStr ℤ m n) D → IsSmoothHerm B → IsSmoothHerm A →
    ∀ (r : (M.restr i).B.ι → X.functionFieldˣ) (hr : IsRatSec (M.restr i).B r) (f g : Pol n),
      IsRatSectionOn (ptIdeal (i (genericPoint X))) A f g → RatOf M A r f g →
        (N.restr i).archInt (M.restr i) D hr =
          ptsIntegral (ptIdeal (i (genericPoint X))) (pot fun _ : Fin D => B) (logNormRat A f g)
def ArchIntegrableOn : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (N M : HermLB (mpStr ℤ m n))
  (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ),
    GlobalTheory.IsArithVar (i ≫ mpStr ℤ m n) D → ∀ (r : (M.restr i).B.ι → X.functionFieldˣ) (hr : IsRatSec (M.restr i).B r),
      (N.restr i).ArchIntegrable (M.restr i) D hr
def VertEq : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)) (A : HermLine (Bk n)) (_ : IsHermRep M A)
  (X : Scheme.{0}) (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (Z : Scheme.{0}) [IsIntegral Z] (j : Z ⟶ X)
  [IsClosedImmersion j] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Γ(Z, ⊤)] (d : ℕ), topologicalKrullDim Z = d →
    topSelfIntersection (ZMod p) ((M.B.pull i).pull j) d = geoNum d (ptIdeal (i (j (genericPoint Z)))) (fun _ => A.a)
def PtLen : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (z : X),
  topologicalKrullDim (closure ({z} : Set X)) = (0 : ℕ) → ∀ a : Fin 0 → Fin (m + 1) → ℤ,
    (geoNum 0 (ptIdeal (i z)) a : ℝ) * Real.log (charOf (ptIdeal (i z))) = Real.log (Nat.card (X.residueField z))
def CurveInt : Prop := ∀ (Z : Scheme.{0}) [IsIntegral Z] (q : Z ⟶ Sp ℤ), GlobalTheory.IsArithVar q 0 → ∀ (L M : HermLB q)
  (r : M.B.ι → Z.functionFieldˣ) (hr : IsRatSec M.B r),
    L.ArchIntegrable M 0 hr ∧ L.archInt M 0 hr = ∑ᶠ σ, ∑ᶠ y : CxPts q σ, logNorm (M.φ σ) r y
def HeightEq (II : IntersectionSystem) : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (N : HermLB (mpStr ℤ m n))
  (A : HermLine (Bk n)) (_ : IsHermRep N A), IsSmoothHerm A → ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
  (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (h : X → ℝ), (N.restr i).IsArithHeight h → ∀ (z : X) (d : ℕ),
    topologicalKrullDim (closure ({z} : Set X)) = d → h z = cycVal II A d (ptIdeal (i z))
def Polar : Prop := ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
  (F : (e : ℕ) → (Fin e → HermLine ι) → ℝ) (D : ℕ) (κ : Type) [Fintype κ] (A₀ : HermLine ι) (A : κ → HermLine ι),
    IsSmoothHerm A₀ → (∀ j, IsSmoothHerm (A j)) → (∀ z, (¬ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A₀.h z = 0) →
    (∀ j z, (¬ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (A j).h z = 0) →
    (∀ (L : Fin (D + 1) → HermLine ι) (s : Equiv.Perm (Fin (D + 1))), (∀ j, IsSmoothHerm (L j)) → F (D + 1) (L ∘ s) = F (D + 1) L) →
    (∀ (L : Fin (D + 1) → HermLine ι) (j : Fin (D + 1)) (B C : HermLine ι), (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm B →
      IsSmoothHerm C → F (D + 1) (Function.update L j (B.tensor C)) =
        F (D + 1) (Function.update L j B) + F (D + 1) (Function.update L j C)) →
    ∀ Φ : MvPolynomial (Option κ) ℝ →ₗ[ℝ] ℝ,
      (∀ a : Option κ → ℤ, Φ (lin (fun o => (a o : ℝ)) ^ (D + 1)) =
        F (D + 1) fun _ => combLine (fun o : Option κ => o.elim A₀ A) a) →
      ∀ n : κ → ℤ, Φ (MvPolynomial.X none * rename some (lin fun i => (n i : ℝ)) ^ D) =
        F (D + 1) (Fin.snoc (fun _ : Fin D => combLine A n) A₀)
end GlobalTheory.CompanionTheory.MixZ



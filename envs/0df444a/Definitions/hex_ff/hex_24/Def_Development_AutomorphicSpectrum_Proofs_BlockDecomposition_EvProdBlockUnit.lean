-- Prove2me | Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvProdBlockUnit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvProdBlockUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:41.576953+00:00
-- url     : https://prove2.me/theorems/ff249944-42da-55b8-af46-a6d8cd13ef5a
-- title:
--   Ev Prod Block Unit
-- statement:
--   Definitions and structural lemmas for Ev Prod Block Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvProdBlockUnit.lean

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_a5.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsUnder
import Definitions.hex_97.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRatioTopEq
import Definitions.hex_63.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdZpowSingle
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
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
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
import Theorems.hex_17.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ev_res
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.MPDict.HermRep
section Main
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
theorem ev_resU {U W : (MP ℤ m n).Opens} (e : W ≤ U) {y : CxPts (mpStr ℤ m n) σ₀}
    (h : y ∈ ptsIn (mpStr ℤ m n) σ₀ W) (u : Γ(MP ℤ m n, U)ˣ) :
    CxPts.ev (mpStr ℤ m n) σ₀ W ((res e u : Γ(MP ℤ m n, W)ˣ) : Γ(MP ℤ m n, W)) y =
      CxPts.ev (mpStr ℤ m n) σ₀ U (u : Γ(MP ℤ m n, U)) y :=
  CxPts.ev_res e h _
theorem ev_prod_zpow {W : (MP ℤ m n).Opens} {y : CxPts (mpStr ℤ m n) σ₀}
    (h : y ∈ ptsIn (mpStr ℤ m n) σ₀ W) {ι : Type} [Fintype ι] (b : ι → Γ(MP ℤ m n, W)ˣ) (e : ι → ℤ) :
    CxPts.ev (mpStr ℤ m n) σ₀ W ((∏ k, b k ^ e k : Γ(MP ℤ m n, W)ˣ) : Γ(MP ℤ m n, W)) y =
      ∏ k, (CxPts.ev (mpStr ℤ m n) σ₀ W (b k : Γ(MP ℤ m n, W)) y) ^ e k := by
  have key : ∀ x : Γ(MP ℤ m n, W)ˣ, CxPts.ev (mpStr ℤ m n) σ₀ W (x : Γ(MP ℤ m n, W)) y =
      ((Units.map (evHom h).toMonoidHom x : ℂˣ) : ℂ) := fun x => ev_eq h _
  rw [key, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, key]
theorem ev_blockUnit {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hy : IsUnder y z)
    (k : Fin (m + 1)) (i j : Bk n k) {W : (MP ℤ m n).Opens}
    (h : W ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) i ⊓ chart ℤ (n k) j)) (hW : y ∈ ptsIn (mpStr ℤ m n) σ₀ W) :
    CxPts.ev (mpStr ℤ m n) σ₀ W (blockUnit i j h : Γ(MP ℤ m n, W)) y = z ⟨k, j⟩ / z ⟨k, i⟩ := by
  have hi : W ≤ blockChart n k i := h.trans ((prB n k).preimage_mono inf_le_left)
  have e1 : (blockUnit i j h : Γ(MP ℤ m n, W)) = pullRatio (prB n k) W i hi j :=
    appLE_ratioOn (φ := prB n k) (i := i) (j := j)
      (inf_le_left : chart ℤ (n k) i ⊓ chart ℤ (n k) j ≤ chart ℤ (n k) i) h
  rw [e1, ← resG_pullRatio (W := blockChart n k i) (hi := le_rfl) hi, CxPts.ev_res hi hW]
  exact (hy k i).2 j (ptsIn_mono hi hW)
theorem ev_prod_blockUnit {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hy : IsUnder y z)
    (c c' : ∀ k, Bk n k) {W : (MP ℤ m n).Opens}
    (h : ∀ k, W ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c k) ⊓ chart ℤ (n k) (c' k)))
    (hW : y ∈ ptsIn (mpStr ℤ m n) σ₀ W) (a : Fin (m + 1) → ℤ) :
    CxPts.ev (mpStr ℤ m n) σ₀ W ((∏ k, blockUnit (c k) (c' k) (h k) ^ a k : Γ(MP ℤ m n, W)ˣ) : Γ(MP ℤ m n, W)) y =
      ∏ k, (z ⟨k, c' k⟩ / z ⟨k, c k⟩) ^ a k := by
  rw [ev_prod_zpow hW]
  exact Finset.prod_congr rfl fun k _ => by rw [ev_blockUnit hy k _ _ (h k) hW]
theorem isUnder_smul {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hy : IsUnder y z)
    (l : Fin (m + 1) → ℂ) (hl : ∀ k, l k ≠ 0) : IsUnder y (fun p => l p.1 * z p) := by
  intro k i
  obtain ⟨h1, h2⟩ := hy k i
  refine ⟨h1.trans ⟨fun h => mul_ne_zero (hl k) h, fun h => right_ne_zero_of_mul h⟩, fun j hj => ?_⟩
  rw [h2 j hj, mul_div_mul_left _ _ (hl k)]
theorem isUnder_of_smul {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (l : Fin (m + 1) → ℂ)
    (hl : ∀ k, l k ≠ 0) (hy : IsUnder y (fun p => l p.1 * z p)) : IsUnder y z := by
  have := isUnder_smul hy (fun k => (l k)⁻¹) fun k => inv_ne_zero (hl k)
  simpa only [inv_mul_cancel_left₀ (hl _)] using this
variable (M : HermLB (mpStr ℤ m n)) (a : Fin (m + 1) → ℤ)
  (u : ∀ (i : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U i ⊓ mchart c)ˣ)
def hval (y : CxPts (mpStr ℤ m n) σ₀) (z : (Σ k, Bk n k) → ℂ) (i : M.B.ι) (c : ∀ k, Bk n k) : ℝ :=
  (∏ k, ‖z ⟨k, c k⟩‖ ^ a k) *
    ‖CxPts.ev (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c) (u i c : Γ(MP ℤ m n, M.B.U i ⊓ mchart c)) y‖ *
      Real.exp ((M.φ σ₀).φ i y / 2)
theorem hval_chart (h1 : (∀ i j c',
      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U j ⊓ mchart c') (u j c') =
        res (inf_le_left : M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ M.B.U j) (M.B.g i j) *
          res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ mchart c') (u i c'))) {y : CxPts (mpStr ℤ m n) σ₀} (z : (Σ k, Bk n k) → ℂ)
    (i j : M.B.ι) (c : ∀ k, Bk n k) (hi : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c))
    (hj : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U j ⊓ mchart c)) :
    hval M a u y z i c = hval M a u y z j c := by
  rw [mem_ptsIn_inf] at hi hj
  have hij : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ M.B.U j ⊓ mchart c) :=
    mem_ptsIn_inf.2 ⟨mem_ptsIn_inf.2 ⟨hi.1, hj.1⟩, hi.2⟩
  have e := congrArg (fun w : Γ(MP ℤ m n, M.B.U i ⊓ M.B.U j ⊓ mchart c)ˣ =>
    CxPts.ev (mpStr ℤ m n) σ₀ _ w.val y) (h1 i j c)
  simp only [Units.val_mul, ev_mul, ev_resU _ hij] at e
  have hg : gv (mpStr ℤ m n) σ₀ M.B i j y ≠ 0 := gv_ne_zero hi.1 hj.1
  have hpos : 0 < ‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ := norm_pos_iff.2 hg
  have ht := (M.φ σ₀).trans i j y hi.1 hj.1
  unfold hval
  rw [e, ht, norm_mul]
  change _ = _ * (‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ * _) * _
  have ex : Real.exp (((M.φ σ₀).φ i y - Real.log (‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ ^ 2)) / 2) =
      Real.exp ((M.φ σ₀).φ i y / 2) / ‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ := by
    rw [Real.log_pow, sub_div, Real.exp_sub]
    congr 1
    rw [show ((2 : ℕ) : ℝ) * Real.log ‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ / 2 =
      Real.log ‖gv (mpStr ℤ m n) σ₀ M.B i j y‖ by push_cast; ring, Real.exp_log hpos]
  rw [ex]
  field_simp
theorem hval_multi (h2 : (∀ i (c' c'' : ∀ k, Bk n k),
      res (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c') (u i c') =
        res (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c'') (u i c'') *
        ∏ k, blockUnit (c' k) (c'' k) (fun _ hx =>
          ⟨mchart_le c' k hx.2.1, mchart_le c'' k hx.2.2⟩ :
            M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c' k) ⊓ chart ℤ (n k) (c'' k))) ^ a k)) {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ}
    (hy : IsUnder y z) (i : M.B.ι) (c c' : ∀ k, Bk n k)
    (hc : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c))
    (hc' : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c')) :
    hval M a u y z i c = hval M a u y z i c' := by
  rw [mem_ptsIn_inf] at hc hc'
  have hcc : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ (mchart c ⊓ mchart c')) :=
    mem_ptsIn_inf.2 ⟨hc.1, mem_ptsIn_inf.2 ⟨hc.2, hc'.2⟩⟩
  have e := congrArg (fun w : Γ(MP ℤ m n, M.B.U i ⊓ (mchart c ⊓ mchart c'))ˣ =>
    CxPts.ev (mpStr ℤ m n) σ₀ _ w.val y) (h2 i c c')
  simp only [Units.val_mul, ev_mul, ev_resU _ hcc] at e
  rw [ev_prod_blockUnit hy c c' (fun k => (fun _ hx => ⟨mchart_le c k hx.2.1, mchart_le c' k hx.2.2⟩ :
    M.B.U i ⊓ (mchart c ⊓ mchart c') ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c k) ⊓ chart ℤ (n k) (c' k)))) hcc a] at e
  have hz : ∀ k, z ⟨k, c k⟩ ≠ 0 := fun k => ((hy k (c k)).1).1 (ptsIn_mono (mchart_le c k) hc.2)
  unfold hval
  rw [e, norm_mul, norm_prod]
  have hk : ∀ k, ‖z ⟨k, c k⟩‖ ^ a k * ‖(z ⟨k, c' k⟩ / z ⟨k, c k⟩) ^ a k‖ = ‖z ⟨k, c' k⟩‖ ^ a k := by
    intro k
    rw [norm_zpow, norm_div, div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ (norm_ne_zero_iff.2 (hz k)))]
  calc (∏ k, ‖z ⟨k, c k⟩‖ ^ a k) * (‖CxPts.ev (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c') (u i c' : Γ(MP ℤ m n, M.B.U i ⊓ mchart c')) y‖ * ∏ k, ‖(z ⟨k, c' k⟩ / z ⟨k, c k⟩) ^ a k‖) * Real.exp ((M.φ σ₀).φ i y / 2)
      = (∏ k, (‖z ⟨k, c k⟩‖ ^ a k * ‖(z ⟨k, c' k⟩ / z ⟨k, c k⟩) ^ a k‖)) * ‖CxPts.ev (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c') (u i c' : Γ(MP ℤ m n, M.B.U i ⊓ mchart c')) y‖ * Real.exp ((M.φ σ₀).φ i y / 2) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = _ := by simp only [hk]
end Main
section Metric
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
def ptC (y : CxPts (mpStr ℤ m n) σ₀) : ∀ k, Bk n k := fun k => ptChart (y.1 (IsLocalRing.closedPoint ℂ)) k
theorem mem_ptC (y : CxPts (mpStr ℤ m n) σ₀) : y ∈ ptsIn (mpStr ℤ m n) σ₀ (mchart (ptC y)) :=
  mem_ptsIn.2 (Set.mem_iInter.2 fun k => mem_ptChart _ k)
variable (M : HermLB (mpStr ℤ m n)) (a : Fin (m + 1) → ℤ)
  (u : ∀ (i : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U i ⊓ mchart c)ˣ)
theorem mem_pick_ptC (y : CxPts (mpStr ℤ m n) σ₀) :
    y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U (pick M.isLB y) ⊓ mchart (ptC y)) :=
  mem_ptsIn_inf.2 ⟨mem_pick M.isLB y, mem_ptC y⟩
open Classical in

def hOf (z : (Σ k, Bk n k) → ℂ) : ℝ :=
  if hz : ∃ y, IsUnder y z then hval M a u hz.choose z (pick M.isLB hz.choose) (ptC hz.choose) else 0
theorem hOf_eq (h1 : (∀ i j c',
      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U j ⊓ mchart c') (u j c') =
        res (inf_le_left : M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ M.B.U j) (M.B.g i j) *
          res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ mchart c') (u i c'))) (h2 : (∀ i (c' c'' : ∀ k, Bk n k),
      res (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c') (u i c') =
        res (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c'') (u i c'') *
        ∏ k, blockUnit (c' k) (c'' k) (fun _ hx =>
          ⟨mchart_le c' k hx.2.1, mchart_le c'' k hx.2.2⟩ :
            M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c' k) ⊓ chart ℤ (n k) (c'' k))) ^ a k))
    (uniq : ∀ (z : (Σ k, Bk n k) → ℂ) (y y' : CxPts (mpStr ℤ m n) σ₀), IsUnder y z → IsUnder y' z → y = y')
    {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hy : IsUnder y z) (i : M.B.ι) (c : ∀ k, Bk n k)
    (hi : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c)) : hOf M a u z = hval M a u y z i c := by
  have hz : ∃ y, IsUnder y z := ⟨y, hy⟩
  rw [hOf, dif_pos hz, uniq z _ _ hz.choose_spec hy]
  have h0 := mem_pick_ptC M y
  rw [mem_ptsIn_inf] at h0 hi
  rw [hval_chart M a u h1 z (pick M.isLB y) i (ptC y) (mem_ptsIn_inf.2 h0) (mem_ptsIn_inf.2 ⟨hi.1, h0.2⟩),
    hval_multi M a u h2 hy i (ptC y) c (mem_ptsIn_inf.2 ⟨hi.1, h0.2⟩) (mem_ptsIn_inf.2 hi)]
theorem hval_pos {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hy : IsUnder y z) (i : M.B.ι)
    (c : ∀ k, Bk n k) (hi : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c)) : 0 < hval M a u y z i c := by
  have hz : ∀ k, z ⟨k, c k⟩ ≠ 0 := fun k =>
    ((hy k (c k)).1).1 (ptsIn_mono (mchart_le c k) (mem_ptsIn_inf.1 hi).2)
  refine mul_pos (mul_pos (Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 (hz k)) _)
    (norm_pos_iff.2 (ev_ne_zero hi (u i c).isUnit))) (Real.exp_pos _)
theorem hval_smul {y : CxPts (mpStr ℤ m n) σ₀} (z : (Σ k, Bk n k) → ℂ) (l : Fin (m + 1) → ℂ) (i : M.B.ι)
    (c : ∀ k, Bk n k) : hval M a u y (fun p => l p.1 * z p) i c = (∏ k, ‖l k‖ ^ a k) * hval M a u y z i c := by
  unfold hval
  simp only [norm_mul, mul_zpow, Finset.prod_mul_distrib]
  ring
def lineOf (h1 : (∀ i j c',
      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U j ⊓ mchart c') (u j c') =
        res (inf_le_left : M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ M.B.U j) (M.B.g i j) *
          res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            M.B.U i ⊓ M.B.U j ⊓ mchart c' ≤ M.B.U i ⊓ mchart c') (u i c'))) (h2 : (∀ i (c' c'' : ∀ k, Bk n k),
      res (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c') (u i c') =
        res (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ M.B.U i ⊓ mchart c'') (u i c'') *
        ∏ k, blockUnit (c' k) (c'' k) (fun _ hx =>
          ⟨mchart_le c' k hx.2.1, mchart_le c'' k hx.2.2⟩ :
            M.B.U i ⊓ (mchart c' ⊓ mchart c'') ≤ prB n k ⁻¹ᵁ (chart ℤ (n k) (c' k) ⊓ chart ℤ (n k) (c'' k))) ^ a k))
    (ex : ∀ (z : (Σ k, Bk n k) → ℂ), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → ∃ y : CxPts (mpStr ℤ m n) σ₀, IsUnder y z)
    (uniq : ∀ (z : (Σ k, Bk n k) → ℂ) (y y' : CxPts (mpStr ℤ m n) σ₀), IsUnder y z → IsUnder y' z → y = y') :
    Geo.HermLine (Bk n) where
  a := a
  h := hOf M a u
  pos z hz := by
    obtain ⟨y, hy⟩ := ex z hz
    rw [hOf_eq M a u h1 h2 uniq hy _ _ (mem_pick_ptC M y)]
    exact hval_pos M a u hy _ _ (mem_pick_ptC M y)
  smul l z hl := by
    by_cases hz : ∃ y, IsUnder y z
    · obtain ⟨y, hy⟩ := hz
      rw [hOf_eq M a u h1 h2 uniq (isUnder_smul hy l hl) _ _ (mem_pick_ptC M y),
        hOf_eq M a u h1 h2 uniq hy _ _ (mem_pick_ptC M y), hval_smul]
    · have hz' : ¬ ∃ y, IsUnder y (fun p => l p.1 * z p) := fun ⟨y, hy⟩ => hz ⟨y, isUnder_of_smul l hl hy⟩
      rw [hOf, dif_neg hz', hOf, dif_neg hz, mul_zero]
end Metric
end GlobalTheory.CompanionTheory.MPDict.HermRep



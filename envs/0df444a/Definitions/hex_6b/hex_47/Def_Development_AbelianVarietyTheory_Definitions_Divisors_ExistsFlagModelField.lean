-- Prove2me | Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:22:42.549194+00:00
-- url     : https://prove2.me/theorems/6b47dd24-3b34-54cc-854d-059f6d1ecc70
-- title:
--   Exists Flag Model Field
-- statement:
--   Definitions and structural lemmas for Exists Flag Model Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsFlagModelField.lean

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b3.hex_02.Thm_GlobalTheory_FlagMod_actR_vec
import Theorems.hex_a4.hex_2b.Thm_GlobalTheory_FlagMod_eq_frX
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_23.hex_73.Thm_GlobalTheory_FlagMod_frX_snd
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_34.hex_02.Thm_GlobalTheory_FlagMod_spMap_ev_top
import Theorems.hex_5f.hex_d3.Thm_GlobalTheory_FlagMod_vec_chg
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_FlagMod_vec_iff_toModel
import Theorems.hex_a7.hex_71.Thm_GlobalTheory_FlagMod_vec_mem_eigLie
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Reg_MChart_nonempty_lift
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_Reg_VecComb_isCombAt_iff_vec
import Theorems.hex_f1.hex_42.Thm_GlobalTheory_Reg_isEigAt_iff_eig
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Reg_vec_bijective
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
section Alg
theorem initSpan_low {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {m : ℕ} (hm : m ≤ 1) {v v' : Fin m → N}
    (h : initSpan R v m = initSpan R v' m) (i : ℕ) : initSpan R v i = initSpan R v' i := by
  rcases i with _ | i
  · simp [initSpan]
  · have e : {j : Fin m | (j : ℕ) < i + 1} = {j : Fin m | (j : ℕ) < m} := by
      ext j; have := j.2; simp only [Set.mem_ofPred_eq]; omega
    unfold initSpan at h ⊢
    rw [e, h]
end Alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Red
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
theorem initSpan_frVec_top {S : Type} [CommRing S] [Algebra c.F S] (P : FrPt Xo c S) (M : MChart Y)
    (h : ⊤ ≤ (frX P ≫ Y.j) ⁻¹ᵁ M.U) (σ : E →+* ℂ) :
    initSpan S (frVec Y P rfl σ) (Dw.mult σ) = eigLie c (frX P ≫ Y.j) σ := by
  obtain ⟨Λ₀⟩ := MChart.nonempty_lift E H Dw l Xo c O β Y M S (ev _ M.U h) (frX P) (frX_snd P)
    (spMap_ev _ M.hU h).symm
  let Λ : M.Lift (ev _ M.U h) P.x := frX_fst P ▸ Λ₀
  have eΛ : Λ.xF = frX P := eq_frX P Λ.xF_fst Λ.xF_snd
  have hv : ∀ j, Λ.Vec ((vec M _ h).symm (frVec Y P rfl σ j)) (P.u σ j) := fun j =>
    (vec_iff_toModel h Λ eΛ (frX_fst P) rfl _ (P.tan σ j)).2 (LinearEquiv.apply_symm_apply _ _).symm
  have heig := GlobalTheory.Reg.isEigAt_iff_eig E H Dw l Xo c O β Y M S _ P.x Λ σ
  obtain ⟨hex, htan, hco⟩ := GlobalTheory.Reg.vec_bijective E H Dw l Xo c O β Y M S _ P.x Λ
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv' => ?_
  · rintro _ ⟨j, -, rfl⟩
    rw [← (vec M _ h).apply_symm_apply (frVec Y P rfl σ j)]
    exact (vec_mem_eigLie M _ h σ _).2 ((heig _ _ (hv j)).1 (P.eig σ j))
  · obtain ⟨cv, rfl⟩ := (vec M _ h).surjective v
    obtain ⟨w, hw⟩ := (hex cv).exists
    obtain ⟨a, ha⟩ := (P.basis σ w (htan cv w hw) ((heig cv w hw).2 ((vec_mem_eigLie M _ h σ _).1 hv'))).exists
    have h4 := (VecComb.isCombAt_iff_vec E H Dw l Xo c O β Y M S _ P.x Λ _ _ (P.u σ) a w hv).1 ha
    refine mem_initSpan.2 ⟨a, fun j hj => absurd j.2 (not_lt.2 hj), ?_⟩
    rw [← (hco w (htan cv w hw)).unique h4 hw, map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
def ofFrames (hm : ∀ σ, Dw.mult σ ≤ 1) (F : Frames Y (𝟙 Y.X)) (hF : F.TopEigen) : FlagModel Y where
  YY := Y.X
  π := 𝟙 _
  proper := inferInstance
  normal := Y.normal
  flat := by rw [Category.id_comp]; exact Y.flat
  F := F
  dense := by
    have : IsIso (genMap (Y := Y) (𝟙 Y.X)) :=
      ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [Category.id_comp, pullback.condition]),
        by apply pullback.hom_ext <;> simp only [genMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          Category.comp_id, Category.id_comp],
        by apply pullback.hom_ext <;> simp only [genMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          Category.comp_id, Category.id_comp]⟩
    exact Y.jQ_dense.preimage (genMap (Y := Y) (𝟙 Y.X)).homeomorph.isOpenMap
  top := hF
  rep S _ _ P := by
    refine ⟨frX P ≫ Y.j, ⟨Category.comp_id _, fun S' _ _ ψ P' hP k z' ez hz hx σ i => ?_⟩,
      fun z hz => (Category.comp_id _).symm.trans hz.1⟩
    refine initSpan_low (hm σ) ?_ i
    rw [hF S' _ (frX_snd P') z' hx k hz σ]
    exact initSpan_frVec_top P' _ (F.inM hz hx) σ
  fin K _ _ z := (Set.finite_singleton z).subset fun z' ⟨hx, _⟩ => by simpa using hx
end Red
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
structure Proj (β : O →+* c.F) where
  m : (E →+* ℂ) → ℕ
  a : ∀ σ, Fin (m σ) → 𝓞 E
  κ : ∀ σ, Fin (m σ) → O
  spec : ∀ σ (R : Type) [CommRing R] [Algebra c.F R] (n : ℕ) (ρ : 𝓞 E →+* Matrix (Fin n) (Fin n) R),
    (∀ b : 𝓞 E, ρ b * (∑ k, algebraMap c.F R (β (κ σ k)) • ρ (a σ k)) =
      algebraMap c.F R (embK c σ b) • ∑ k, algebraMap c.F R (β (κ σ k)) • ρ (a σ k)) ∧
    ∀ x : Fin n → R, (∀ b : 𝓞 E, (ρ b).mulVec x = algebraMap c.F R (embK c σ b) • x) →
      (∑ k, algebraMap c.F R (β (κ σ k)) • ρ (a σ k)).mulVec x = x
variable {Y : Model Xo c β} {S : Type} [CommRing S]
def str (x : Sp S ⟶ Y.X) : O →+* S := (ev (x ≫ Y.s) ⊤ le_top).comp (toΓ O)
theorem str_eq {x : Sp S ⟶ Y.X} {g : O →+* S} (h : x ≫ Y.s = spMap g) : str x = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((spMap_ev_top _).trans h))
theorem ev_str (M : MChart Y) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) (o : O) :
    ev x M.U h (str (tau M.hU) o) = str x o := by
  have : str x = (ev x M.U h).comp (str (tau M.hU)) := str_eq (by
    rw [← spMap_comp', str, spMap_ev_top, ← Category.assoc]
    exact congrArg (· ≫ Y.s) (spMap_ev x M.hU h).symm)
  rw [this]; rfl
variable (p : Proj β)
def pm (M : MChart Y) (σ : E →+* ℂ) : Matrix (Fin M.n) (Fin M.n) Γ(Y.X, M.U) :=
  ∑ k, str (tau M.hU) (p.κ σ k) • M.ρ (p.a σ k)
theorem pm_map (M : MChart Y) (σ : E →+* ℂ) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) :
    (pm p M σ).map (ev x M.U h) = ∑ k, str x (p.κ σ k) • (M.ρ (p.a σ k)).map (ev x M.U h) := by
  ext i j
  simp only [pm, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, ev_str]
theorem vec_pm (M : MChart Y) (σ : E →+* ℂ) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) (cv : Fin M.n → S) :
    vec M x h (((pm p M σ).map (ev x M.U h)).mulVec cv) =
      ∑ k, str x (p.κ σ k) • actR Y.t.act (p.a σ k) (vec M x h cv) := by
  rw [pm_map, Matrix.sum_mulVec, map_sum]
  simp only [Matrix.smul_mulVec, map_smul, actR_vec]
def GenIn (Y : Model Xo c β) : Prop :=
  ∀ M : MChart Y, ∃ (L : Type) (_ : Field L) (_ : Algebra c.F L) (y : Sp L ⟶ Xo.XF c)
    (h : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ M.U), y ≫ pullback.snd _ _ = spMap (algebraMap c.F L) ∧
      Function.Injective (ev (y ≫ Y.j) M.U h)
variable (Y) in

structure ECh where
  M : GChart Y
  V : Y.X.Opens
  le : V ≤ M.U
  u : ∀ σ : E →+* ℂ, Matrix (Fin M.n) (Fin (Dw.mult σ)) Γ(Y.X, V)
  w : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin M.n) Γ(Y.X, V)
  wu : ∀ σ, w σ * u σ = 1
  uw : ∀ σ, u σ * w σ = (pm p M.toMChart σ).map (resG Y.X le)
variable {p}
theorem ECh.fix_iff (k : ECh Y p) (σ : E →+* ℂ) (z : Sp S ⟶ Y.X) (hz : ⊤ ≤ z ⁻¹ᵁ k.V) (h : ⊤ ≤ z ⁻¹ᵁ k.M.U)
    (cv : Fin k.M.n → S) : ((pm p k.M.toMChart σ).map (ev z _ h)).mulVec cv = cv ↔
      ∃ a, ((k.u σ).map (ev z _ hz)).mulVec a = cv := by
  have e : (pm p k.M.toMChart σ).map (ev z _ h) = (k.u σ).map (ev z _ hz) * (k.w σ).map (ev z _ hz) := by
    rw [← Matrix.map_mul, k.uw]
    ext i j
    exact (ev_res z _ hz h _).symm
  rw [e, ← Matrix.mulVec_mulVec]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨a, rfl⟩
  rw [Matrix.mulVec_mulVec (M := (k.w σ).map _), ← Matrix.map_mul, k.wu, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec]
variable (p) in

def eigFrames (hm : ∀ σ, Dw.mult σ ≤ 1) (hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V) : Frames Y (𝟙 Y.X) where
  J := ECh Y p
  U k := k.V
  cover := eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hc x)
  M k := k.M
  le k := k.le
  u k := k.u
  split k σ := ⟨k.w σ, k.wu σ⟩
  tri k k' σ := by
    have : Subsingleton (Fin (Dw.mult σ)) := Fin.subsingleton_iff_le_one.2 (hm σ)
    let Cm : Matrix (Fin k.M.n) (Fin k'.M.n) Γ(Y.X, k.V ⊓ k'.V) := (chg k.M.toMChart k'.M.toMChart).map
      (Scheme.Hom.appLE (𝟙 Y.X) (k.M.U ⊓ k'.M.U) (k.V ⊓ k'.V) (inf_le_inf k.le k'.le)).hom
    let Um : Matrix (Fin k'.M.n) (Fin (Dw.mult σ)) Γ(Y.X, k.V ⊓ k'.V) := (k'.u σ).map (resG Y.X inf_le_right)
    let Wm : Matrix (Fin (Dw.mult σ)) (Fin k.M.n) Γ(Y.X, k.V ⊓ k'.V) := (k.w σ).map (resG Y.X inf_le_left)
    let Vm : Matrix (Fin k.M.n) (Fin (Dw.mult σ)) Γ(Y.X, k.V ⊓ k'.V) := (k.u σ).map (resG Y.X inf_le_left)
    refine ⟨Wm * (Cm * Um), fun i j h => absurd (Subsingleton.elim _ _) h.ne, ?_⟩
    show Cm * Um = Vm * (Wm * (Cm * Um))
    have euw : Vm * Wm = ((pm p k.M.toMChart σ).map (resG Y.X k.le)).map (resG Y.X inf_le_left) := by
      rw [← k.uw]; exact Matrix.map_mul.symm
    rw [← Matrix.mul_assoc, euw]
    ext i j
    refine ext_ev fun S _ z hz => ?_
    have a := le_preimage_mono inf_le_left hz
    have b := le_preimage_mono inf_le_right hz
    have a' := le_preimage_mono k.le a
    have b' := le_preimage_mono k'.le b
    have ab := le_preimage_inf a' b'
    have h1 := (k'.fix_iff σ z b b' _).2 ⟨Pi.single j 1, rfl⟩
    have h2 := congrArg (vec k'.M.toMChart z b') h1
    rw [vec_pm, ← vec_chg k.M.toMChart k'.M.toMChart z a' b' ab, ← vec_pm] at h2
    have h3 := congrFun ((vec _ _ _).injective h2) i
    have e1 : ∀ s t, ev z _ hz ((Scheme.Hom.appLE (𝟙 Y.X) (k.M.U ⊓ k'.M.U) (k.V ⊓ k'.V)
        (inf_le_inf k.le k'.le)).hom (chg k.M.toMChart k'.M.toMChart s t)) =
        ev z _ ab (chg k.M.toMChart k'.M.toMChart s t) := fun s t =>
      (ev_appLE z (𝟙 Y.X) _ hz (by rw [Category.comp_id]; exact ab) _).trans
        (by rw [ev_congr (Category.comp_id z) _ _ ab])
    rw [Matrix.mulVec_single_one] at h3
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.col_apply] at h3
    simp only [Cm, Um, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, e1, ev_res z _ hz a, ev_res z _ hz b,
      ev_res z _ a a']
    exact h3.symm
end Frames
section Gen
end Gen
end GlobalTheory.FlagMod.LowRank



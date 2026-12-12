-- Prove2me | Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:23.465592+00:00
-- url     : https://prove2.me/theorems/ede6656f-1d1b-5c33-9097-05f57e57ec3f
-- title:
--   Is Noetherian Ring Completed Stalk Siegel Fibre Power
-- statement:
--   Definitions and structural lemmas for Is Noetherian Ring Completed Stalk Siegel Fibre Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsNoetherianRingCompletedStalkSiegelFibrePower.lean

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_3d.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsPelRepIsPEL
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_56.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRegularLocalRingAdicCompletion
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeomRegFibAdicCompletionOfEssFiniteTypeInt
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_ChartBaseChange_push_injective
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_CoordAdd_push_injective
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_CycAwayReg_isDedekindDomain_cycAway
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Diag_isGrpPullback
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_ca.hex_8f.Thm_GlobalTheory_ExtendRig_isRegularRing_stalk
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_72.hex_42.Thm_GlobalTheory_GenericExt_flat_fromSpecStalk
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0d.hex_7d.Thm_GlobalTheory_LocalRingGeneralisation_flat_fromSpecStalk
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_58.hex_31.Thm_GlobalTheory_Reg_ChartGenerator_flat_fromSpecStalk
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_RegularCompletion_isRegularLocalRing_adicCompletion
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_47.hex_0c.Thm_GlobalTheory_SiegelPull_diag_iso
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_cd.hex_c5.Thm_GlobalTheory_SiegelPull_push_secPull
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_SiegelPull_secPull_left
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_dd.Thm_GlobalTheory_StabTriv_isUnit_natCast
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_0c.Thm_GlobalTheory_ThetaInValues_isUnit_natCast
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_80.hex_51.Thm_GlobalTheory_UnivPol_isUnit_natCast
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_of_isRegularLocalRing
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth
import Theorems.hex_8d.hex_c0.Thm_GlobalTheory_siegPre_pullback
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_smooth_powObj_hom
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_37.hex_5f.Thm_P2M_GlobalTheory_SiegelPull_push_secPull__2fba64864566
import Theorems.hex_63.hex_c9.Thm_P2M_GlobalTheory_SiegelTor_cycBase___447328cb2f7f
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_73.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gen_refl
import Theorems.hex_64.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_isGrpPullback
import Theorems.hex_21.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_isSquare
import Theorems.hex_5a.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_lift_id_one
import Theorems.hex_a3.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_lift_one_id
import Theorems.hex_41.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_lift_swap
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (powObj powPr powIsLimit)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LowChart
section Pull
variable {S S' : Scheme.{0}} {h M : ℕ} {B : Type} [CommRing B] {ζ : B} {s : S ⟶ Sp B}
def siegPull (c : SiegPre h M ζ s) (f : S' ⟶ S) (s' : S' ⟶ Sp B) (hs : f ≫ s = s') : SiegPre h M ζ s' where
  A := (Over.pullback f).obj c.A
  ab :=
    { comm := by have := c.ab.comm; infer_instance
      smooth := by have := c.ab.smooth; show Smooth (pullback.snd _ _); infer_instance
      proper := by have := c.ab.proper; show IsProper (pullback.snd _ _); infer_instance
      geomConnected := by
        have := c.ab.geomConnected
        show GeometricallyConnected (pullback.snd _ _); infer_instance }
  P := c.P.pull (Pdiv.PullbackComparison.pφ₂ f c.A)
  isLB := pull_isLB c.isLB (Pdiv.PullbackComparison.pφ₂ f c.A)
  rig₁ := by
    obtain ⟨t₁, ht₁⟩ := c.rig₁
    exact gen_chartPull (chartPullLinComb c.P _ _ _ _ (Pdiv.PullbackComparison.pφ f c.A)
      (fun _ => Pdiv.PullbackComparison.lift_one_id f c.A)) t₁ ht₁
  rig₂ := by
    obtain ⟨t₂, ht₂⟩ := c.rig₂
    exact gen_chartPull (chartPullLinComb c.P _ _ _ _ (Pdiv.PullbackComparison.pφ f c.A)
      (fun _ => Pdiv.PullbackComparison.lift_id_one f c.A)) t₂ ht₂
  symm := LBIso.chartPull (ReciprocityTheory.ChartRestriction.G.Geo.Tor.chartPullPull c.P _ _ rfl)
      (chartPullLinComb c.P _ _ _ _ (Pdiv.PullbackComparison.pφ₂ f c.A) (fun _ => Pdiv.PullbackComparison.lift_swap f c.A)) c.symm
  lev := fun a => GlobalTheory.SiegelPull.secPull (Pdiv.PullbackComparison.isGrpPullback f c.A) (c.lev a)
  lev_add := fun a b => GlobalTheory.SiegelPull.push_injective (Pdiv.PullbackComparison.isGrpPullback f c.A) _ (by
    rw [map_mul, GlobalTheory.SiegelPull.push_secPull', GlobalTheory.SiegelPull.push_secPull', GlobalTheory.SiegelPull.push_secPull', c.lev_add, MonObj.comp_mul])
  lev_tors := fun a => GlobalTheory.SiegelPull.push_injective (Pdiv.PullbackComparison.isGrpPullback f c.A) _ (by
    rw [map_pow, map_one, GlobalTheory.SiegelPull.push_secPull', ← MonObj.comp_pow, c.lev_tors, MonObj.comp_one])
  geom := fun k _ _ x β z hx hz => by
    have pb := Pdiv.PullbackComparison.isGrpPullback f c.A
    obtain ⟨g₁, g₂, g₃⟩ := c.geom k (x ≫ f) β z (by rw [Category.assoc, hs, hx]) hz
    refine ⟨fun a => Iff.trans ?_ (g₁ a), fun g hg => ?_, fun a b => ?_⟩
    · rw [← (GlobalTheory.SiegelPull.push_injective pb (Over.mk x)).eq_iff, GlobalTheory.SiegelPull.push_secPull, map_one]
      rfl
    · obtain ⟨a, ha⟩ := g₂ (pushHom pb (Over.mk x) g) (by
        have := congrArg (pushHom pb (Over.mk x)) hg
        rw [map_pow, map_one] at this
        exact this)
      exact ⟨a, GlobalTheory.SiegelPull.push_injective pb _ ((GlobalTheory.SiegelPull.push_secPull pb _ _).trans ha)⟩
    · exact (weilIs_grpPullback_of_comm S S' c.A _ f (Pdiv.PullbackComparison.pφ f c.A) _ _ (pull_isLB c.isLB _)
        (pull_isLB (pull_isLB c.isLB (Pdiv.PullbackComparison.pφ₂ f c.A)) _) pb
        (GlobalTheory.SiegelPull.diag_iso (Pdiv.PullbackComparison.isSquare f c.A) (Pdiv.PullbackComparison.gen_refl _ (pull_isLB c.isLB (Pdiv.PullbackComparison.pφ₂ f c.A))))
        (Over.mk x) M _ _ _ _ _
        (congrArg (fun q => q.left) (GlobalTheory.SiegelPull.push_secPull pb (c.lev a) (Over.mk x)).symm)
        (congrArg (fun q => q.left) (GlobalTheory.SiegelPull.push_secPull pb (c.lev b) (Over.mk x)).symm)).2 (g₃ a b)
theorem siegPB_siegPull (c : SiegPre h M ζ s) (f : S' ⟶ S) (s' : S' ⟶ Sp B) (hs : f ≫ s = s') :
    SiegPB (siegPull c f s' hs) c f :=
  ⟨Pdiv.PullbackComparison.pφ f c.A, Pdiv.PullbackComparison.pφ₂ f c.A, Pdiv.PullbackComparison.isGrpPullback f c.A, Pdiv.PullbackComparison.isSquare f c.A,
    Pdiv.PullbackComparison.gen_refl _ (pull_isLB c.isLB _), fun a => GlobalTheory.SiegelPull.secPull_left (Pdiv.PullbackComparison.isGrpPullback f c.A) _⟩
theorem principal_siegPull (c : SiegPre h M ζ s) (f : S' ⟶ S) (s' : S' ⟶ Sp B) (hs : f ≫ s = s')
    (hc : c.Principal) : (siegPull c f s' hs).Principal :=
  (GlobalTheory.siegPre_pullback h M B ζ S S' s s' f c hs).2 _ (siegPB_siegPull c f s' hs) hc
end Pull
end GlobalTheory.LowChart
namespace GlobalTheory.LowChart
section Pow
variable {o : Type} [CommRing o] {ζ : o} {h n : ℕ} (F : ZM.SFam h n ζ)
abbrev powA (r : ℕ) : Over F.X := powObj F.univ.A r
def toO (r : ℕ) : (powA F r).left ⟶ Sp o := (powA F r).hom ≫ F.s
abbrev coord {r : ℕ} (i : Fin r) : powA F r ⟶ F.univ.A := powPr F.univ.A i
variable {F}
def lift {T : Scheme.{0}} (u : T ⟶ F.X) {r : ℕ} (p : Fin r → (T ⟶ F.univ.A.left))
    (hp : ∀ i, p i ≫ F.univ.A.hom = u) : T ⟶ (powA F r).left :=
  ((powIsLimit F.univ.A r).lift (Fan.mk (Over.mk u) fun i => Over.homMk (p i) (hp i))).left
variable (F)
abbrev siegAt {T : Scheme.{0}} {r : ℕ} (f : T ⟶ (powA F r).left) (s' : T ⟶ Sp o) (hs : f ≫ toO F r = s') :
    SiegPre h n ζ s' :=
  siegPull F.univ (f ≫ (powA F r).hom) s' (by rw [Category.assoc]; exact hs)
def ptAt {T : Scheme.{0}} {r : ℕ} (f : T ⟶ (powA F r).left) (s' : T ⟶ Sp o) (hs : f ≫ toO F r = s') (i : Fin r) :
    𝟙_ (Over T) ⟶ (siegAt F f s' hs).A :=
  Over.homMk (pullback.lift (f ≫ (coord F i).left) (𝟙 T) (by
      rw [Category.assoc, Over.w (coord F i)]; exact (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
def cAt {T : Scheme.{0}} {r : ℕ} (f : T ⟶ (powA F r).left) (s' : T ⟶ Sp o) (hs : f ≫ toO F r = s')
    (a : Fin r → ℤ) : 𝟙_ (Over T) ⟶ (siegAt F f s' hs).A :=
  ∏ i, ptAt F f s' hs i ^ a i
end Pow
end GlobalTheory.LowChart
namespace GlobalTheory.LowChart
section Base
variable {o : Type} [CommRing o] {ζ : o} {h n : ℕ} (F : ZM.SFam h n ζ) {r : ℕ} (y : (powA F r).left)
instance smooth_toO : Smooth (toO F r) := by
  have := F.smooth
  have : Smooth F.s := SmoothOfRelativeDimension.smooth (h * (h + 1) / 2) F.s
  have := F.univ.ab.smooth
  have := GlobalTheory.smooth_powObj_hom F.univ.A r
  unfold toO
  infer_instance
instance isLocallyNoetherian_powA [IsNoetherianRing o] : IsLocallyNoetherian (powA F r).left :=
  LocallyOfFiniteType.isLocallyNoetherian (toO F r)
variable [IsNoetherianRing o]
abbrev W : Type :=
  AdicCompletion (maximalIdeal ((powA F r).left.presheaf.stalk y)) ((powA F r).left.presheaf.stalk y)
def toPow : Sp (W F y) ⟶ (powA F r).left := GlobalTheory.fromSpecCompletedStalk _ y
def base : o →+* W F y := (Spec.preimage (toPow F y ≫ toO F r)).hom
theorem spMap_base : spMap (base F y) = toPow F y ≫ toO F r := by
  show Spec.map (CommRingCat.ofHom (Spec.preimage (toPow F y ≫ toO F r)).hom) = _
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
abbrev sieg : SiegPre h n ζ (spMap (base F y)) := siegAt F (toPow F y) _ (spMap_base F y).symm
abbrev pt (i : Fin r) : 𝟙_ (Over (Sp (W F y))) ⟶ (sieg F y).A := ptAt F (toPow F y) _ (spMap_base F y).symm i
abbrev c₀ (a : Fin r → ℤ) : 𝟙_ (Over (Sp (W F y))) ⟶ (sieg F y).A := cAt F (toPow F y) _ (spMap_base F y).symm a
theorem principal_sieg : (sieg F y).Principal :=
  principal_siegPull _ _ _ _ F.princ
abbrev cLev (a : Fin r → ℤ) : 𝟙_ (Over (Sp (W F y))) ⟶ (sieg F y).A := c₀ F y ((n : ℤ) • a)
end Base
end GlobalTheory.LowChart
namespace GlobalTheory.LowChart
section Props
variable {o : Type} [CommRing o] {ζ : o} {h n : ℕ} (F : ZM.SFam h n ζ) {r : ℕ} (y : (powA F r).left)
theorem isRegularLocalRing_stalk [IsRegularRing o] : IsRegularLocalRing ((powA F r).left.presheaf.stalk y) := by
  have : IsRegularRing ((powA F r).left.presheaf.stalk y) :=
    GlobalTheory.ExtendRig.isRegularRing_stalk GlobalTheory.isRegularRing_of_smooth o (toO F r) y
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
theorem isRegularLocalRing_W_of_isRegularRing [IsRegularRing o] : IsRegularLocalRing (W F y) := by
  have := isRegularLocalRing_stalk F y
  exact GlobalTheory.RegularCompletion.isRegularLocalRing_adicCompletion _
theorem isDomain_W_of_isRegularRing [IsRegularRing o] : IsDomain (W F y) := by
  have := isRegularLocalRing_W_of_isRegularRing F y
  exact (GlobalTheory.isDomain_and_isIntegrallyClosed_of_isRegularLocalRing _).1
end Props
end GlobalTheory.LowChart
namespace GlobalTheory.LowChart
section Zero
open SiegelTor
variable (n : ℕ) (hn : 3 ≤ n)
theorem isUnit_zetaAway (n : ℕ) (hn : 3 ≤ n) : IsUnit (zetaAway n) := by
  rw [← cycBase_ζ (show n ≠ 0 by omega)]
  exact (cycBase (show n ≠ 0 by omega)).ζ.isUnit
def zeroFam : ZM.SFam 0 n (zetaAway n) :=
  ZM.SFamModel.zeroFamLevel (isUnit_zetaAway n hn) (isUnit_natCast (show n ≠ 0 by omega)) (by omega)
instance : IsRegularRing (cycAway n) := by
  have := GlobalTheory.CycAwayReg.isDedekindDomain_cycAway n
  infer_instance
def primeUnder {r : ℕ} (y : (powA (zeroFam n hn) r).left) : PrimeSpectrum (cycAway n) := toO (zeroFam n hn) r y
example (r : ℕ) (y : (powA (zeroFam n hn) r).left) : IsDomain (W (zeroFam n hn) y) := isDomain_W_of_isRegularRing _ y
example (r : ℕ) (y : (powA (zeroFam n hn) r).left) : IsRegularLocalRing (W (zeroFam n hn) y) := isRegularLocalRing_W_of_isRegularRing _ y
example (r : ℕ) (y : (powA (zeroFam n hn) r).left) : (sieg (zeroFam n hn) y).Principal := principal_sieg _ y
end Zero
end GlobalTheory.LowChart
namespace GlobalTheory.LowChart
section Flat
variable {o : Type} [CommRing o] {ζ : o} {h n : ℕ} (F : ZM.SFam h n ζ) {r : ℕ} (y : (powA F r).left)
  [IsNoetherianRing o]
theorem flat_spMap_base : Flat (spMap (base F y)) := by
  rw [spMap_base, toPow, GlobalTheory.fromSpecCompletedStalk]
  have h₁ : Flat (Spec.map (CommRingCat.ofHom (algebraMap ((powA F r).left.presheaf.stalk y) (W F y)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have := GlobalTheory.LocalRingGeneralisation.flat_fromSpecStalk (powA F r).left y
  infer_instance
theorem flat_base : (base F y).Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 (flat_spMap_base F y)
theorem injective_base [IsDomain o] : Function.Injective (base F y) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  algebraize [base F y]
  have : Module.Flat o (W F y) := flat_base F y
  have hreg := IsSMulRegular.of_ne_zero (M := W F y) h0
  have e : a • (1 : W F y) = a • 0 := by
    rw [Algebra.smul_def, _root_.mul_one, smul_zero]
    exact ha
  exact one_ne_zero (hreg e)
theorem charZero_W_of_charZero [IsDomain o] [CharZero o] : CharZero (W F y) :=
  charZero_of_injective_ringHom (injective_base F y)
example (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (y : (powA (zeroFam n hn) r).left) : CharZero (W (zeroFam n hn) y) :=
  charZero_W_of_charZero _ y
end Flat
end GlobalTheory.LowChart



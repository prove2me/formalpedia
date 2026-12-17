-- Prove2me | solution 1 for GlobalTheory.Mean4O.RootLine.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:48:28.156861+00:00
-- url     : https://prove2.me/submissions/5497e0a3-525e-4cce-94ab-37e839c4ed97

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_a1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEq
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalCoordinatesExtendProjectiveSpace
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Theorems.hex_2c.hex_02.Thm_GlobalTheory_Mean4O_RootLine_unitAt_of_pow
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_Mean4O_RootLine_unitAt_fnMap
import Theorems.hex_b0.hex_50.Thm_GlobalTheory_Mean4O_RootLine_unitAt_of_pow_of_preimmersion
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_Mean4O_RootLine_fnOf_pull_g
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_Mean4O_RootLine_exists_lb
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mean4O_RootLine_j_gen_specializes
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_Mean4O_RootLine_isPreimmersion_j
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_ProjSpace_comp_genericPoint_specializes
import Theorems.hex_3d.hex_d4.Thm_GlobalTheory_ProjSpace_fnMap_comp
import Theorems.hex_75.hex_b4.Thm_GlobalTheory_ProjSpace_fnMap_congr
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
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
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_TrueGeo_InducedPow_valAt_pow
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_cf.hex_6c.Thm_GlobalTheory_TrueGeo_Res_valAt_pow
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_24.hex_d1.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_pow
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_ZH_RatModel_isNoetherian
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_bc.hex_bc.Thm_P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RootLine
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.Mean4O.RootLine
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : LB M.X) (m : ℕ), 0 < m → LineNorm.Add.GivenBy A.D (eqn A.D) A.lg M L m → ∃ S : Finset Y.Fn, ∀ (V : Cover Y) (ρ : V.X ⟶ M.X), V.j ≫ ρ = V.π ≫ M.j → (∀ a ∈ S, ∃ g : V.G.functionField, g ^ m = V.φ a) → ∃ B : LB V.X, B.IsLB ∧ ∃ r, V.FinInd A B r := by
  classical
  intro F _ _ C Y A M L m hm ⟨r, hL, hr, hfin⟩
  have := M.ar.isNoetherian
  have := M.ar.isIntegral
  have hcov : (Set.univ : Set M.X) ⊆ ⋃ i, (L.U i : Set M.X) := fun x _ =>
    have ⟨i, hi⟩ := Opens.mem_iSup.1 (hL.cover.ge (Set.mem_univ x))
    Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun i => (L.U i : Set M.X)) (fun i => (L.U i).isOpen) hcov
  refine ⟨T.image fun i => (r fun _ => i : Y.Fn), fun V ρ hρ hS => ?_⟩
  obtain ⟨hπ, hφ⟩ := V.φ_eq_fnMap
  have hj := j_gen_specializes V
  have hM := SmallSec.j_gen_specializes M
  have := isPreimmersion_j V
  have hpt (x : V.G) : ρ (V.j x) = M.j (V.π x) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg (fun f : V.G ⟶ M.X => f x) hρ).trans
      (Scheme.Hom.comp_apply _ _ _))
  have hρη : ρ (genericPoint V.X) ⤳ genericPoint M.X := by
    refine ((genericPoint_specializes (V.j (genericPoint V.G))).map ρ.continuous).trans ?_
    rw [hpt]
    exact (hπ.map M.j.continuous).trans hM
  have hcomp (t : M.X.functionField) : fnMap V.j hj (fnMap ρ hρη t) = V.φ (fnMap M.j hM t) := by
    rw [hφ, ← ProjSpace.fnMap_comp V.j ρ hj hρη (ProjSpace.comp_genericPoint_specializes _ _ hj hρη),
      ← ProjSpace.fnMap_comp V.π M.j hπ hM (ProjSpace.comp_genericPoint_specializes _ _ hπ hM)]
    exact ProjSpace.fnMap_congr hρ _ _ t
  choose g₀ hg₀ using fun i : T => hS _ (Finset.mem_image_of_mem _ i.2)
  have h0 (i : T) : g₀ i ≠ 0 := fun e =>
    (map_ne_zero V.φ).2 (Units.ne_zero _) ((hg₀ i).symm.trans (by rw [e, zero_pow hm.ne']))
  choose G hG using fun i => fnMap_surjective V.j hj (g₀ i)
  obtain ⟨a, hB, hrat⟩ := exists_lb V.j hj (fun i : T => ρ ⁻¹ᵁ L.U i) (eq_top_iff.2 fun x _ => by
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (ρ x)))
      exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hx⟩) G (fun i => Units.mk0 (g₀ i) (h0 i)) hG (fun i i' x hx => by
      have hx' : ρ x ∈ L.U i ⊓ L.U i' := hx
      have h' := gen_mem hx'
      have h'' : genericPoint Y.X ∈ (L.pull M.j).U (fun _ => i) ⊓ (L.pull M.j).U fun _ => i' :=
        ⟨Set.mem_iInter.2 fun _ => hM.mem_open (L.U i).isOpen h'.1,
          Set.mem_iInter.2 fun _ => hM.mem_open (L.U i').isOpen h'.2⟩
      refine unitAt_of_pow (V.normal x).2 hm ?_
      have e : (G i / G i') ^ m = fnMap ρ hρη (fnOf _ h' (L.g i i').val) := by
        apply (fnMap V.j hj).injective
        rw [hcomp, ← fnOf_pull_g L M.j hM (fun _ => i) (fun _ => i') h'' h', map_pow, map_div₀, hG, hG, div_pow,
          hg₀, hg₀, ← map_div₀, hr.isRatSec _ _ h'', mul_div_cancel_right₀ _ (Units.ne_zero _)]
      rw [e]
      exact unitAt_fnMap ρ hρη (unitAt_fnOf hx' _ _))
  have hpow (i : T) (y : Y.X) : (V.φ (genAt A.D y) * g₀ i) ^ m =
      V.φ (((eqn A.D y)⁻¹ ^ m * r (fun _ => i) : Y.Fnˣ) : Y.Fn) := by
    rw [mul_pow, hg₀, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  have hu (i : T) (x : V.G) (hx : ρ (V.j x) ∈ L.U i) :
      UnitAt (V.π x) (((eqn A.D (V.π x))⁻¹ ^ m * r (fun _ => i) : Y.Fnˣ) : Y.Fn) := by
    rw [hpt] at hx
    have := ((Base.isEqn_eqn A.D (V.π x)).nsmul m).iff_unitAt.1
      (hr.isEqn (fun _ => i) (V.π x) (Set.mem_iInter.2 fun _ => hx))
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← inv_pow] at this
  have hu' (i : T) (x : V.G) (hx : ρ (V.j x) ∈ L.U i) : UnitAt x (V.φ (genAt A.D (V.π x)) * g₀ i) := by
    refine unitAt_of_pow_of_preimmersion V.normal V.j hj hm ?_
    rw [hpow, hφ]
    exact unitAt_fnMap V.π hπ (hu i x hx)
  refine ⟨_, hB, _, hrat, fun i x hx => hu' _ x (Set.mem_iInter.1 hx PUnit.unit), fun v e y z yt i e₁ e₂ hi => ?_⟩
  have H := hfin v e y (yt ≫ ρ) (fun _ => (i PUnit.unit).1)
    (by rw [← Category.assoc, e₂, Category.assoc, hρ, ← Category.assoc, e₁]) hi
  have hmem : ρ (V.j (below z)) ∈ L.U (i PUnit.unit).1 := by
    have h1 : (z ≫ V.j) (IsLocalRing.closedPoint _) ∈ ρ ⁻¹ᵁ L.U (i PUnit.unit).1 := by
      rw [← e₂]
      exact hi (Set.mem_univ _)
    exact h1
  have hb : V.π (below z) = below y.1 := by
    rw [← e₁]
    rfl
  have k₁ := hu _ _ hmem
  have k₂ := hu' _ _ hmem
  have k₃ := valAt_fnMap V.π hπ z k₁.regAt
  rw [← hφ, ← hpow, valAt_pow k₂.regAt, e₁, hb] at k₃
  rw [← k₃, map_pow, Real.log_pow] at H
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm.ne') H
end GlobalTheory.Mean4O.RootLine

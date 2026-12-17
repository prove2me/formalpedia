-- Prove2me | solution 1 for AnalyticReference.An.exists_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:14.500375+00:00
-- url     : https://prove2.me/submissions/81c293cf-f325-4716-a73d-15e57e422f51

import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
import Definitions.hex_26.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExists
import Definitions.hex_0a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
import Definitions.hex_b3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPshStatement
import Definitions.hex_0e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedAtlasSmoothPotentialLocalStatement
import Definitions.hex_34.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedAtlasSncSectionStatement
import Definitions.hex_e7.hex_ed.Def_Development_WeilBound_CoreStatements_CentralCharts_CommonMembers
import Theorems.hex_39.hex_24.Thm_AnalyticReference_An_isLiftSys
import Theorems.hex_9a.hex_67.Thm_AnalyticReference_An_exists_line
import Theorems.hex_64.hex_8e.Thm_AnalyticReference_An_local_of_tame
import Theorems.hex_c4.hex_5c.Thm_AnalyticReference_An_pshOn_of_local
import Theorems.hex_ec.hex_e3.Thm_AnalyticReference_An_size_of_tame
import Theorems.hex_ed.hex_cd.Thm_AnalyticReference_An_smoothOn_of_tame
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line
import Theorems.hex_67.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_fs_conj
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_smooth_continuous
import Theorems.hex_78.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_central_regular
import Theorems.hex_3f.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_fsHerm_isSmoothHerm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7c.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_enlarging_constants_smooth_members
import Theorems.hex_5e.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_fs_pos_potential
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Published_GoodChernNumbers_line
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1d.hex_47.Thm_GlobalTheory_T_adapted_atlas_smooth_potential_local
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_T_adapted_atlas_snc_section
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_T_conjugation_antiholomorphic_charts
import Theorems.hex_f3.hex_0d.Thm_GlobalTheory_T_conjugation_invariant_singular_potential
import Theorems.hex_f5.hex_c1.Thm_GlobalTheory_T_lift_system_complex_conjugation
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_T_lift_system_real_structure
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_T_singular_potential_log_growth_psh
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c4.hex_e2.Thm_GlobalTheory_UU_Transl_exists_line
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_13.hex_de.Thm_GlobalTheory_ZH_TorsCrd_cen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_d5.hex_b2.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_interior_bdry_eq_empty
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Semi_nb
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}
namespace AnalyticReference.An
theorem _root_.solution (hR : RegGlobalStatement) (R : AnLogRes P ⊤ n) (L : LocPot R.X) (s : R.X → R.X → ℂ) {nb : ℕ}
    (m : Fin nb → ℕ) (W : Fin nb → Set R.X) (hL : IsPotential R.A L) (hs : IsSection R.A L s)
    (snc : IsSNC R.A L s m W) (hn : ∀ y, logNormSec L s y ≤ 0)
    (hcb : ∀ x x', SameOrbit (R.lift x' x') (Cj.cj (R.lift x x)) → (x' ∈ bdry s ↔ x ∈ bdry s) ∧ rW L s x' = rW L s x)
    (d : K → ℤ) (u : R.X → ℝ) (cen : Prop)
    (huc : ∀ x x', SameOrbit (R.lift x' x') (Cj.cj (R.lift x x)) → u x' = u x)
    (hT : ∀ x, ∃ ψ a M, NChart R.A (R.U x) L s x ψ a M ∧ Tame a fun t => u (ψ.symm t))
    (hP : ∀ x ∉ bdry s, ∃ ψ : OpenPartialHomeomorph R.X (Fin n → ℂ), IsCompatChart R.A ψ ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      PshAt0 (fun t => Real.log ((fsHerm J d).h (R.lift x (ψ.symm t))) + u (ψ.symm t)) ∧
      (cen → PshAt0 fun t => -1 * (Real.log ((fsHerm J d).h (R.lift x (ψ.symm t))) + u (ψ.symm t)))) :
    ∃ ph phT line C₅ C t₀, IsMember R L s d u cen ph phT line C₅ C t₀ := by
  obtain ⟨hA, hfs, hΘ⟩ := fs_pos_potential K J P n R
  have hfd : IsSmoothHerm (fsHerm J d) := StepW.fsHerm_isSmoothHerm K J d
  have hth := hA _ hfd
  have hsys := isLiftSys R
  obtain ⟨c, hspec, hcont, hinv⟩ := GlobalTheory.T.lift_system_complex_conjugation hsys
  have hanal := GlobalTheory.T.conjugation_antiholomorphic_charts hsys c hspec hcont
  have hsm := smoothOn_of_tame hT
  obtain ⟨C₁, hC₁⟩ := size_of_tame hn hT
  have hpsh : IsPshOn R.A (bdry s)ᶜ (potOf R (fsHerm J d) + LocPot.ofFun u) := by
    refine pshOn_of_local _ (fun x z hz => ?_) fun z hz => ?_
    · obtain ⟨V, h1, h2, G, h3, h4⟩ := hth.2 x z z ⟨hz.1, R.mem_U z⟩
      refine ⟨V, h1, h2, G, h3, fun w hw => ?_⟩
      have := h4 w ⟨⟨hw.1.1, hw.1.2.1⟩, hw.2.1⟩
      show (potOf R (fsHerm J d)).φ x w + u w - ((potOf R (fsHerm J d)).φ z w + u w) = _
      linarith
    · obtain ⟨ψ, h1, h2, h3, h4, -⟩ := hP z hz
      exact ⟨ψ, h1, h2, h3, h4⟩
  obtain ⟨C₅, hsw⟩ := GlobalTheory.T.singular_potential_log_growth_psh n R.X R.A L s nb m W hL hs snc hn _ u C₁ hth hsm hpsh hC₁
  have hlines : ∀ (phT : ℝ → R.X → ℝ) (t₀ : ℝ), (∀ t, 0 < t → t ≤ t₀ → R.A.Smooth (phT t)) →
      (∀ t x, phT t (c x) = phT t x) → ∃ line : ℝ → HermLine J,
      (∀ t, (line t).a = d ∧ IsSmoothHerm (line t) ∧ IsConjInvariantH (line t)) ∧
      (∀ t, 0 < t → t ≤ t₀ → ∀ x, Real.log ((line t).h (R.lift x x)) =
        Real.log ((fsHerm J d).h (R.lift x x)) + phT t x) := by
    intro phT t₀ h1 h2
    have : ∀ t, ∃ B : HermLine J, (B.a = d ∧ IsSmoothHerm B ∧ IsConjInvariantH B) ∧ (0 < t → t ≤ t₀ → ∀ x,
        Real.log (B.h (R.lift x x)) = Real.log ((fsHerm J d).h (R.lift x x)) + phT t x) := fun t => by
      by_cases ht : 0 < t ∧ t ≤ t₀
      · obtain ⟨B, b1, b2, b3, b4⟩ := exists_line R c hspec d (phT t) (h1 t ht.1 ht.2) (h2 t)
        exact ⟨B, ⟨b1, b2, b3⟩, fun _ _ => b4⟩
      · exact ⟨fsHerm J d, ⟨rfl, hfd, Cj.fs_conj d⟩, fun a b => absurd ⟨a, b⟩ ht⟩
    choose line h3 h4 using this
    exact ⟨line, h3, h4⟩
  by_cases hcen : cen
  · have hneg : IsPshOn R.A (bdry s)ᶜ ((potOf R (fsHerm J d) + LocPot.ofFun u).rsmul (-1)) := by
      refine pshOn_of_local _ (fun x z hz => ?_) fun z hz => ?_
      · obtain ⟨V, h1, h2, G, h3, h4⟩ := hth.2 x z z ⟨hz.1, R.mem_U z⟩
        refine ⟨V, h1, h2, fun w => -G w, fun j y hy => (h3 j y hy).neg, fun w hw => ?_⟩
        have := h4 w ⟨⟨hw.1.1, hw.1.2.1⟩, hw.2.1⟩
        show -1 * ((potOf R (fsHerm J d)).φ x w + u w) - -1 * ((potOf R (fsHerm J d)).φ z w + u w) = _
        rw [Complex.neg_re]
        linarith
      · obtain ⟨ψ, h1, h2, h3, -, h4⟩ := hP z hz
        exact ⟨ψ, h1, h2, h3, h4 hcen⟩
    obtain ⟨u', C₀, hu', heq, p1, p2, s1, r1, c1⟩ := FA.central_regular R.A (potOf R (fsHerm J fun _ => 1)) L s m W
      hL hs snc hn (hA _ hfs) hΘ _ u C₅ hsw hneg
    have hc1 := Cj.smooth_continuous hu'
    have hd : Dense (bdry s)ᶜ := interior_eq_empty_iff_dense_compl.1 (LeviFormBoundaryTopology.interior_bdry_eq_empty hs snc)
    have hcp : ∀ y, u' (c y) = u' y :=
      congrFun (Continuous.ext_on hd (hc1.comp hcont) hc1 fun y hy => by
        have hy' : c y ∉ bdry s := fun h => hy ((hcb _ _ (hspec y)).1.1 h)
        show u' (c y) = u' y
        rw [heq _ hy', heq _ hy, huc _ _ (hspec y)])
    obtain ⟨line, l1, l2⟩ := hlines (fun _ => u') (Real.exp (-Real.exp 1)) (fun _ _ _ => hu') fun _ => hcp
    exact ⟨u', fun _ => u', line, C₀, C₀, _, s1, r1, c1, heq, l1, l2, fun _ _ => ⟨p2, p1⟩⟩
  · obtain ⟨B, hB⟩ := GlobalTheory.T.adapted_atlas_snc_section R.A L s m W hL hs snc hn
    obtain ⟨C₆, hg⟩ := GlobalTheory.T.adapted_atlas_smooth_potential_local n R.X R.A B L s nb m W hL hs snc hn hB u hsm fun x => by
      obtain ⟨ψ, a, M, h, ht⟩ := hT x
      obtain ⟨V', c, h1, h2, h3, h4⟩ := local_of_tame hn h ht
      exact ⟨ψ, V', c, h.1, h1, h2, h3, fun x' a b => (h4 x' a b).2⟩
    obtain ⟨m₁, -, -⟩ := enlarging_constants_smooth_members n R.X R.A (potOf R (fsHerm J fun _ => 1)) L s nb m W
      hL hs snc hn (hA _ hfs) hΘ
    have hsw' := m₁ _ _ _ _ (le_max_left C₅ C₆) hsw
    obtain ⟨C, t₀, phT, r, c2⟩ := hR R.A B _ L s m W (hA _ hfs) hΘ hL hs snc hn hB _ u _ hsw' (hg _ (le_max_right _ _))
    have hthc := GlobalTheory.T.lift_system_real_structure hsys c hspec hcont hanal (fsHerm J d) (Cj.fs_conj d) (potOf R (fsHerm J d)) fun x =>
      ⟨Set.univ, isOpen_univ, trivial, fun _ => 0, fun _ => analyticOnNhd_const,
        fun z _ => (sub_self _).trans Complex.zero_re.symm⟩
    obtain ⟨C', t', r', c'⟩ := GlobalTheory.T.conjugation_invariant_singular_potential n R.X R.A _ L s nb m W hL hs snc hn (hA _ hfs) hΘ c hcont hinv hanal
      (fun y => (hcb _ _ (hspec y)).1) (fun y => (hcb _ _ (hspec y)).2) _ u phT C t₀ hth hthc
      (fun y _ => huc _ _ (hspec y)) r c2
    obtain ⟨line, l1, l2⟩ := hlines (fun t y => (phT t y + phT t (c y)) / 2) t' (fun t h0 h1 => (r'.2.2 t h0 h1).1)
      fun t x => by rw [hinv, add_comm]
    exact ⟨u, _, line, C₅, C', t', hsw, r', c', fun _ _ => rfl, l1, l2, fun h => absurd h hcen⟩
end AnalyticReference.An

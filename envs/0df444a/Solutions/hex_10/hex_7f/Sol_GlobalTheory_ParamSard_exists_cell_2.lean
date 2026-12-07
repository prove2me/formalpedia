-- Prove2me | solution 2 for GlobalTheory.ParamSard.exists_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:32.697628+00:00
-- url     : https://prove2.me/submissions/018c7923-bf8b-47a4-b419-3d6a82f29f08

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_eb.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_KappaStatementHolds
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimple
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_KapPf_kappa_statement_holds
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_99.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_isOpen_dom
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_be.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_cpt
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_24.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_bchar_ne
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_9d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_ne
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_e2.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_orth_mem_dom
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ParamSard
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ParamSard
theorem _root_.solution {r : ℕ} (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) :
    ∃ O : Set (Frame X.Ψ r), IsOpen O ∧ (∀ b ∈ Bor X.Ψ r, rmul x0 b ∈ O) ∧
      ∀ y ∈ O, ∃ z ∈ OmF X x0, ∃ b ∈ Bor X.Ψ r, y = rmul (cpt X x0 z) b ∧
      ∀ (L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ), IsBEq X L w0 →
        (∀ k, IsBEq X L (s k)) → w0 (cpt X x0 z) ≠ 0 →
        (fderiv ℂ (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
          s k (cpt X x0 u) / w0 (cpt X x0 u) : V (nd X))) z).det ≠ 0 →
        (fderiv ℂ (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
          s k (cpt X y u) / w0 (cpt X y u) : V (nd X))) 0).det ≠ 0 := by
  have hod : x0 ∈ X.dom := IW.orth_mem_dom X _ ho
  obtain ⟨Δ, zOf, bOf, hΔ, -, hz, -, hsplit, huniq⟩ := lu_holds r X x0 ho
  have hO : IsOpen {x | x ∈ X.dom ∧ Δ x ≠ 0} :=
    (FourierCoefficientDomain.isOpen_dom X).inter (isOpen_ne_fun hΔ.continuous continuous_const)
  refine ⟨{x | x ∈ X.dom ∧ Δ x ≠ 0}, hO, fun b hb => ?_, fun y hy => ?_⟩
  · have h0 := huniq 0 (IW.zero_mem_OmF X _ ho) b hb
    rw [IW.cpt_zero] at h0
    exact ⟨OntoS.dom_rmul X hod hb, h0.1⟩
  obtain ⟨h1, h2, h3⟩ := hsplit y hy.1 hy.2
  refine ⟨zOf y, h1, bOf y, h2, h3, fun L w0 s hw0 hs hwx hdet => ?_⟩
  have hcd := OntoB.cd_cpt X y
  set U : Set (V (nd X)) := cpt X y ⁻¹' {x | x ∈ X.dom ∧ Δ x ≠ 0} with hUd
  have hU : IsOpen U := hO.preimage hcd.continuous
  have h0U : (0 : V (nd X)) ∈ U := by
    show cpt X y 0 ∈ {x | x ∈ X.dom ∧ Δ x ≠ 0}
    rwa [IW.cpt_zero]
  set Φ : V (nd X) → V (nd X) := fun u => zOf (cpt X y u) with hΦdef
  have hΦ : DifferentiableOn ℂ Φ U :=
    hz.comp (hcd.differentiable (by simp)).differentiableOn fun _ h => h
  have hΦ0 : Φ 0 = zOf y := by
    show zOf (cpt X y 0) = _
    rw [IW.cpt_zero]
  have hJ : (fderiv ℂ Φ 0).det = bchar (kapW X) (bOf (cpt X y 0)) :=
    KapPf.kappa_statement_holds r X y x0 1 U Φ (fun u => bOf (cpt X y u)) hU hΦ
      (fun u hu => ⟨hu.1, (hsplit _ hu.1 hu.2).2.1, by
        rw [FundSetPf.lact_one]; exact (hsplit _ hu.1 hu.2).2.2⟩) 0 h0U
  have hJ0 : (fderiv ℂ Φ 0).det ≠ 0 := hJ ▸ OntoE.bchar_ne X _ (hsplit _ h0U.1 h0U.2).2.1
  have hΦd : DifferentiableAt ℂ Φ 0 := hΦ.differentiableAt (hU.mem_nhds h0U)
  have hnx : OmF X x0 ∈ 𝓝 (zOf y) := (OntoB.isOpen_OmF X x0).mem_nhds h1
  set F : V (nd X) → V (nd X) := fun u : V (nd X) =>
    (WithLp.toLp 2 fun k => s k (cpt X x0 u) / w0 (cpt X x0 u) : V (nd X)) with hF
  have hFd : DifferentiableAt ℂ F (zOf y) := by
    have hw : DifferentiableAt ℂ (fun u => w0 (cpt X x0 u)) (zOf y) :=
      (OntoB.hol_comp X x0 hw0.1).differentiableAt hnx
    have hsk : ∀ k, DifferentiableAt ℂ (fun u => s k (cpt X x0 u)) (zOf y) := fun k =>
      (OntoB.hol_comp X x0 (hs k).1).differentiableAt hnx
    rw [hF]
    refine (differentiableAt_piLp 2).2 fun k => ?_
    have := (hsk k).mul (hw.inv hwx)
    simp only [div_eq_mul_inv]
    exact this
  have hev : (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
      s k (cpt X y u) / w0 (cpt X y u) : V (nd X))) =ᶠ[𝓝 0] F ∘ Φ := by
    filter_upwards [hU.mem_nhds h0U] with u hu
    obtain ⟨g1, g2, g3⟩ := hsplit _ hu.1 hu.2
    have g1' : cpt X x0 (zOf (cpt X y u)) ∈ X.dom := g1
    show _ = F (Φ u)
    rw [hF]
    show (WithLp.toLp 2 _ : V (nd X)) = WithLp.toLp 2 _
    congr 1
    funext k
    have a1 := (hs k).2 _ g1' _ g2
    have a2 := hw0.2 _ g1' _ g2
    rw [← g3] at a1 a2
    rw [a1, a2, mul_div_mul_left _ _ (OntoE.bchar_ne X L g2)]
  rw [hev.fderiv_eq, fderiv_comp 0 (by rwa [hΦ0]) hΦd, hΦ0]
  have : ((fderiv ℂ F (zOf y)).comp (fderiv ℂ Φ 0)).det =
      (fderiv ℂ F (zOf y)).det * (fderiv ℂ Φ 0).det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    rfl
  rw [this]
  exact mul_ne_zero hdet hJ0
end GlobalTheory.ParamSard

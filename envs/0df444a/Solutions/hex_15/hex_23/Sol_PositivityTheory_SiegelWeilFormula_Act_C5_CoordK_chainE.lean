-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.chainE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:03:21.777749+00:00
-- url     : https://prove2.me/submissions/339f4c25-d2ea-4e45-96fb-50484b2987a2

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Theorems.hex_2d.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_phi_apply
import Theorems.hex_71.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_phi_symm_apply
import Theorems.hex_60.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_sh_apply
import Theorems.hex_3b.hex_07.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_sh_symm_apply
import Theorems.hex_5f.hex_fa.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_sh_mp
import Theorems.hex_e6.hex_e2.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_phi_add
import Theorems.hex_b4.hex_96.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_phi_map
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_11.hex_fe.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map
import Theorems.hex_23.hex_99.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_bot_univ
import Theorems.hex_89.hex_00.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_mp_of_vaddInv
import Theorems.hex_60.hex_e4.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_vaddInv_bot_prod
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]
  {νu : Measure U} [SFinite νu] {lam : Measure N} [SFinite lam] [lam.IsAddLeftInvariant]
  {μZ : Measure Z} [SFinite μZ] [μZ.IsAddLeftInvariant] [μZ.IsAddRightInvariant] {lam' : Measure N'} [SFinite lam']
  {ΓN : AddSubgroup N} {ΓZ : AddSubgroup Z} {ΓN' : AddSubgroup N'} [Countable ΓN] [Countable ΓZ] [Countable ΓN']
  {P : N ≃ᵐ (Z × N')} {c : ℝ≥0∞} {𝓖 : Set N} {𝓩 : Set Z} {𝓖' : Set N'} {τ : U × N' → Z}
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution (hPc : lam.map P = c • (μZ.prod lam')) (hPadd : ∀ a b, P (a + b) = P a + P b)
    (hΓ : ∀ β, β ∈ ΓN ↔ (P β).1 ∈ ΓZ ∧ (P β).2 ∈ ΓN')
    (h𝓖 : IsAddFundamentalDomain ΓN 𝓖 lam) (h𝓩 : IsAddFundamentalDomain ΓZ 𝓩 μZ)
    (h𝓖' : IsAddFundamentalDomain ΓN' 𝓖' lam') (hτ : Measurable τ) (f : U × N → ℝ≥0∞) (H : N' × (U × Z) → ℝ≥0∞)
    (hf : ∀ γ ∈ ΓN, ∀ u β, f (u, γ + β) = f (u, β))
    (hH : ∀ g ∈ ΓZ, ∀ w : N' × (U × Z), H (w.1, (w.2.1, g + w.2.2)) = H w)
    (hfH : ∀ u β, f (u, β) = H ((P β).2, (u, (P β).1 + τ (u, (P β).2)))) :
    ∫⁻ p, f p ∂(νu.prod (lam.restrict 𝓖)) =
      c * ∫⁻ q, H q ∂((lam'.restrict 𝓖').prod (νu.prod (μZ.restrict 𝓩))) := by
  set Φ := phi (U := U) P
  set S := sh τ hτ
  set m := lam'.prod (νu.prod μZ)
  set m' := (lam'.restrict 𝓖').prod (νu.prod μZ)
  set S3 : Set (N' × (U × Z)) := 𝓖' ×ˢ (Set.univ ×ˢ 𝓩)
  set S4 : Set (N' × (U × Z)) := Set.univ ×ˢ (Set.univ ×ˢ 𝓩)

  set Γ₀ : AddSubgroup (U × N) := (⊥ : AddSubgroup U).prod ΓN
  set Γt : AddSubgroup (N' × (U × Z)) := ΓN'.prod ((⊥ : AddSubgroup U).prod ΓZ)
  set Γ₂ : AddSubgroup (N' × (U × Z)) := (⊥ : AddSubgroup N').prod ((⊥ : AddSubgroup U).prod ΓZ)
  have : VAddInvariantMeasure Γ₀ (U × N) (νu.prod lam) :=
    vaddInv_bot_prod νu lam ΓN (fun y _ => measurePreserving_add_left lam y)
  have : VAddInvariantMeasure ((⊥ : AddSubgroup U).prod ΓZ) (U × Z) (νu.prod μZ) :=
    vaddInv_bot_prod νu μZ ΓZ (fun y _ => measurePreserving_add_left μZ y)
  have : VAddInvariantMeasure Γ₂ (N' × (U × Z)) m' :=
    vaddInv_bot_prod (lam'.restrict 𝓖') (νu.prod μZ) _ (fun y hy => mp_of_vaddInv _ _ y hy)

  have hT0 : IsAddFundamentalDomain Γ₀ (Set.univ ×ˢ 𝓖) (νu.prod lam) := fd_prod' (fd_bot_univ νu) h𝓖
  have hS3 : IsAddFundamentalDomain Γt S3 m := fd_prod' h𝓖' (fd_prod' (fd_bot_univ νu) h𝓩)
  have hmemt : ∀ g : Γt, (Φ.symm (g : N' × (U × Z))) ∈ Γ₀ := by
    intro g
    have hg := AddSubgroup.mem_prod.1 g.2
    have hg2 := AddSubgroup.mem_prod.1 hg.2
    rw [phi_symm_apply]
    refine AddSubgroup.mem_prod.2 ⟨hg2.1, (hΓ _).2 ?_⟩
    rw [MeasurableEquiv.apply_symm_apply]
    exact ⟨hg2.2, hg.1⟩
  have hT1 : IsAddFundamentalDomain Γ₀ (Φ ⁻¹' S3) (νu.prod lam) := by
    refine hS3.preimage_of_equiv (f := Φ) ⟨Φ.measurable, ?_⟩ (e := fun g => ⟨Φ.symm g, hmemt g⟩) ?_ ?_
    · rw [phi_map hPc]; exact Measure.smul_absolutelyContinuous
    · refine ⟨fun g g' h => Subtype.ext (Φ.symm.injective (congrArg Subtype.val h)), fun g => ?_⟩
      refine ⟨⟨Φ g, ?_⟩, Subtype.ext (Φ.symm_apply_apply _)⟩
      have hg := AddSubgroup.mem_prod.1 g.2
      rw [phi_apply]
      have hP := (hΓ _).1 hg.2
      exact AddSubgroup.mem_prod.2 ⟨hP.2, AddSubgroup.mem_prod.2 ⟨hg.1, hP.1⟩⟩
    · intro g p
      show Φ (Φ.symm g + p) = g + Φ p
      rw [phi_add hPadd, MeasurableEquiv.apply_symm_apply]
  have hS4 : IsAddFundamentalDomain Γ₂ S4 m' := fd_prod' (fd_bot_univ _) (fd_prod' (fd_bot_univ νu) h𝓩)
  have hSmp : MeasurePreserving S m' m' := sh_mp hτ _ _ _
  have hS5 : IsAddFundamentalDomain Γ₂ (S.symm ⁻¹' S4) m' := by
    refine hS4.preimage_of_equiv (f := S.symm) hSmp.symm.quasiMeasurePreserving (e := id) Function.bijective_id ?_
    intro g w
    have hg := AddSubgroup.mem_prod.1 g.2
    have hg2 := AddSubgroup.mem_prod.1 hg.2
    show S.symm ((g : N' × (U × Z)) + w) = (g : N' × (U × Z)) + S.symm w
    rw [sh_symm_apply, sh_symm_apply]
    rw [AddSubgroup.mem_bot] at hg2 hg
    ext
    · rfl
    · rfl
    · simp only [Prod.snd_add, Prod.fst_add, hg.1, hg2.1, zero_add]; abel

  have eS3 : m.restrict S3 = (lam'.restrict 𝓖').prod (νu.prod (μZ.restrict 𝓩)) := by
    simp only [m, S3, ← Measure.prod_restrict, Measure.restrict_univ]
  have eS4 : m'.restrict S4 = (lam'.restrict 𝓖').prod (νu.prod (μZ.restrict 𝓩)) := by
    simp only [m', S4, ← Measure.prod_restrict, Measure.restrict_univ]
  have hpt : ∀ p, f p = H (S (Φ p)) := by
    rintro ⟨u, β⟩
    rw [hfH, phi_apply, sh_apply]
  calc ∫⁻ p, f p ∂(νu.prod (lam.restrict 𝓖))
      = ∫⁻ p in Set.univ ×ˢ 𝓖, f p ∂(νu.prod lam) := by rw [← Measure.prod_restrict, Measure.restrict_univ]
    _ = ∫⁻ p in Φ ⁻¹' S3, f p ∂(νu.prod lam) := by
        refine hT0.setLIntegral_eq hT1 f fun g p => ?_
        have hg := AddSubgroup.mem_prod.1 g.2
        rw [AddSubgroup.mem_bot] at hg
        obtain ⟨u, β⟩ := p
        show f ((g : U × N) + (u, β)) = f (u, β)
        have e : (g : U × N) + (u, β) = (u, (g : U × N).2 + β) := by ext <;> simp [hg.1]
        rw [e, hf _ hg.2]
    _ = ∫⁻ p in Φ ⁻¹' S3, H (S (Φ p)) ∂(νu.prod lam) := by simp only [← hpt]
    _ = ∫⁻ w in S3, H (S w) ∂((νu.prod lam).map Φ) := by
        rw [Φ.measurableEmbedding.restrict_map, Φ.measurableEmbedding.lintegral_map]
    _ = c * ∫⁻ w in S3, H (S w) ∂m := by rw [phi_map hPc, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = c * ∫⁻ w in S4, H (S w) ∂m' := by rw [eS3, ← eS4]
    _ = c * ∫⁻ w in S.symm ⁻¹' S4, H w ∂m' := by
        congr 1
        have e : S ⁻¹' (S.symm ⁻¹' S4) = S4 := by ext w; simp
        have h := hSmp.setLIntegral_comp_preimage_emb S.measurableEmbedding H (S.symm ⁻¹' S4)
        rw [e] at h
        exact h
    _ = c * ∫⁻ w in S4, H w ∂m' := by
        congr 1
        refine hS5.setLIntegral_eq hS4 H fun g w => ?_
        have hg := AddSubgroup.mem_prod.1 g.2
        have hg2 := AddSubgroup.mem_prod.1 hg.2
        rw [AddSubgroup.mem_bot] at hg hg2
        show H ((g : N' × (U × Z)) + w) = H w
        have e : (g : N' × (U × Z)) + w = (w.1, (w.2.1, (g : N' × (U × Z)).2.2 + w.2.2)) := by
          ext <;> simp [hg.1, hg2.1]
        rw [e, hH _ hg2.2]
    _ = c * ∫⁻ q, H q ∂((lam'.restrict 𝓖').prod (νu.prod (μZ.restrict 𝓩))) := by rw [eS4]
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK

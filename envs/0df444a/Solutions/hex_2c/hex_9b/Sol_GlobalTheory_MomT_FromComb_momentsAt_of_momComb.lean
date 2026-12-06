-- Prove2me | solution 1 for GlobalTheory.MomT.FromComb.momentsAt_of_momComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:17.596383+00:00
-- url     : https://prove2.me/submissions/22bd948f-9d93-44ef-b82e-1e373259274f

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_a8.hex_8e.Thm_GlobalTheory_MomT_FromComb_hfInt_goodLifts
import Theorems.hex_bd.hex_bf.Thm_GlobalTheory_MomT_FromComb_mulSub_le
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_MomT_FromComb_pow_smul_goodLifts
import Theorems.hex_4a.hex_88.Thm_GlobalTheory_MomT_FromComb_U_mem_ThSp
import Theorems.hex_2d.hex_a8.Thm_GlobalTheory_MomT_FromComb_exists_liftY
import Theorems.hex_d5.hex_66.Thm_GlobalTheory_MomT_FromComb_eNat_mem
import Theorems.hex_e8.hex_72.Thm_GlobalTheory_MomT_FromComb_coefIn_Wop
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_MomT_FromComb_exists_image
import Theorems.hex_1b.hex_49.Thm_GlobalTheory_MomT_FromComb_pairN_smul
import Theorems.hex_49.hex_2e.Thm_GlobalTheory_MomT_FromComb_kap_add_right
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_7c.hex_14.Thm_Formalism_FG_FormalGroupLawMap_coe_injective
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_HfInt_mono
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_57.hex_a2.Thm_Formalism_L2_Ker_I3_JetMomEq_lamC_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9a.hex_bb.Thm_GlobalTheory_ApproxIdem_exists_isIdem
import Theorems.hex_06.hex_29.Thm_GlobalTheory_CommutatorCharacter_exists_continuous_character
import Theorems.hex_ca.hex_a7.Thm_GlobalTheory_CommutatorCharacter_vecHom_apply
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_55.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_goodBasis_smul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_30.hex_f3.Thm_GlobalTheory_NormalisedTranslate_delta_ne_zero
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_79.hex_5e.Thm_GlobalTheory_ThetaShift_Wop_add_lattice
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.MomT.FromComb
theorem _root_.solution (B : Base D cc δ) {χ : IdE D → ℂ} (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : IsChi D χ)
    (hs : SplitK D p) {Ω : ℂ_[p]} (h : I3.JetMomEq.MomComb D cc δ B χ p lam Ω) : MomentsAt D cc δ (B.eNat χ) lam Ω := by
  have hp := (Fact.out : p.Prime)
  have hE := GlobalTheory.ApproxIdem.exists_isIdem D p lam hs
  intro N N' L L' hA t ht
  have hI := hermitian_form_integral_values D cc hcc δ hδ (GlobalTheory.NormalisedTranslate.delta_ne_zero B) N N' L L' hA
  obtain ⟨s, -, hsp, hh⟩ := h N N' L L' hA 1 (fun _ => t) (fun _ => L) (fun _ => L') (fun _ => ht)
    (fun _ => ⟨hA, ⟨1, by simp, by simp, by simp⟩, ⟨1, by simp, by simp, by simp⟩⟩)
  obtain ⟨n₀, h0, hn₀, ht⟩ := ht
  refine ⟨n₀, hn₀, fun r b hb => ?_⟩
  obtain ⟨hb', hm⟩ := GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodBasis_smul D cc δ L L' (Nat.Coprime.mul_left hn₀ hsp) b hb
  obtain ⟨μ, hμ, -, h1, -⟩ := hh (fun _ => 1) (fun _ => ⟨one_mem _, by rw [I3.JetMomEq.lamC_one]; simp⟩) r _ hb' fun i => by
    obtain ⟨x, hx, e⟩ := hm i
    exact ⟨n₀ • x, nsmul_mem hx _, e.trans (by rw [mul_comm, mul_smul])⟩
  simp only [one_mul, Finset.univ_unique, Finset.sum_singleton] at h1
  obtain ⟨ν, hν, hνμ⟩ := exists_image (scale p r (n₀ * s)) μ hμ
  refine ⟨ν, hν, fun n y hy => ⟨coefIn_Wop B hcc hδ hχ hA h0 ht (mulSub_le _ _ (pow_smul_goodLifts lam hy)), ?_⟩⟩
  intro m y' g hg
  obtain ⟨ε, hε⟩ := hE (2 * n + 2)
  obtain ⟨yt, hx, hl⟩ := exists_liftY lam hE hb hsp hε hy
  set x := liftY D (tor0 D cc δ) δ p n ε (fun i => ((n₀ * s : ℕ) : D.host.E) • b i) yt with hxd
  obtain ⟨l, rfl⟩ : ∃ l, y = x + l := ⟨y - x, by abel⟩
  have hlg : l ∈ goodLifts D (tor0 D cc δ) lam n₀ n L L' := by simpa using sub_mem hy hx
  rw [add_sub_cancel_left] at hl
  rw [GlobalTheory.ThetaShift.Wop_add_lattice D _ N N' _ p hp (IO.HfInt_mono _ (mulSub_le n₀ _) hI) _
    (U_mem_ThSp _ hI (eNat_mem B χ hcc hδ hA) ht) x l hl ⟨n, pow_smul_goodLifts lam hx⟩
    (hfInt_goodLifts lam hI n₀ n x hx l hlg), hνμ]
  refine h1 n ε hε yt m y' _ ?_
  obtain ⟨ψ, hψ, hψ'⟩ := GlobalTheory.CommutatorCharacter.exists_continuous_character D cc δ p lam N N' _ hI n r _ x hb'.2
    (mulSub_le _ _ (pow_smul_goodLifts lam hx))
  have hd : DenseRange fun (a : Fin r → ℕ) (i : Fin r) => (a i : ℤ_[p]) :=
    DenseRange.piMap fun _ : Fin r => PadicInt.denseRange_natCast (p := p)
  have key : g.comp (scale p r (n₀ * s)) = ψ * ∏ j, pairC D lam Ω (fun i => ((n₀ * s : ℕ) : D.host.E) • b i) (y' j) := by
    refine ContinuousMap.coe_injective (hd.equalizer (by fun_prop) (by fun_prop) (funext fun a => ?_))
    have e1 := hg fun i => n₀ * s * a i
    have e2 := hψ' fun i => (a i : ℤ)
    have e3 : ∑ i, ((n₀ * s * a i : ℕ) : D.host.E) • b i = ∑ i, (a i : D.host.E) • ((n₀ * s : ℕ) : D.host.E) • b i :=
      Finset.sum_congr rfl fun i _ => by rw [smul_smul, Nat.cast_mul _ (a i), mul_comm]
    have hw : vecOf D cc δ (∑ i, (a i : D.host.E) • ((n₀ * s : ℕ) : D.host.E) • b i) ∈ La D (tor0 D cc δ) L L' := by
      rw [← GlobalTheory.CommutatorCharacter.vecHom_apply, map_sum]
      exact sum_mem fun i _ => by rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact nsmul_mem (hb'.2 i) _
    rw [e3] at e1
    change _ = lamC lam (kap D _ (vecOf D cc δ _) _) * _ at e1
    rw [kap_add_right _ hI x hw (mulSub_le _ _ hl)] at e1
    simp only [Int.cast_natCast] at e2
    simp only [Nat.cast_mul _ (a _)] at e1
    simp only [Function.comp_apply, ContinuousMap.mul_apply, ContinuousMap.prod_apply, ContinuousMap.comp_apply, e2]
    refine e1.trans ?_
    congr 1
    exact Finset.prod_congr rfl fun j _ => (pairN_smul lam Ω b _ _ _).symm
  intro a
  rw [key, ContinuousMap.mul_apply, hψ, ContinuousMap.prod_apply]
  rfl
end GlobalTheory.MomT.FromComb

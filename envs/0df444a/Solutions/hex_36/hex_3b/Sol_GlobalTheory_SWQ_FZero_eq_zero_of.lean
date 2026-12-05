-- Prove2me | solution 1 for GlobalTheory.SWQ.FZero.eq_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:02.682973+00:00
-- url     : https://prove2.me/submissions/bafa1558-6aa3-414c-ad09-0ca3f08647ae

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_SWQ_FZero_bdd_of_periodic
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_SWQ_FZero_integrableOn_of_bdd
import Theorems.hex_55.hex_60.Thm_GlobalTheory_SWQ_FZero_mem_of_chi
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_SWQ_FZero_compact_Q
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_SWQ_RatLattice_mem_closure_iff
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ.FZero
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (a : Fin N → F) (hψ : IsCharAF F ψ)
    (hann : ∀ x : AF F, (∀ ξ : F, ψ (x * algebraMap F (AF F) ξ) = 1) → ∃ ξ : F, x = algebraMap F (AF F) ξ)
    (ha : ∀ l, a l ≠ 0) (hL : ∀ u, u ∈ Lat F N ↔ ∃ ξ, u = rat ξ)
    {K : Set (Fin N → AF F)} (hK : IsCompact K) (hKc : ∀ u, ∃ ξ, u - rat ξ ∈ K)
    (μ : Measure (Fin N → AF F)) (hμ : μ.IsAddHaarMeasure) (D : Set (Fin N → AF F))
    (hD : IsAddFundamentalDomain (Lat F N) D μ) (hDf : μ D ≠ ∞)
    (P : (Fin N → AF F) → ℂ) (hPc : Continuous P) (hPp : ∀ ξ u, P (rat ξ + u) = P u)
    (hcoef : ∀ ξ : Fin N → F, ∫ u in D, P u * ψ (-(Bd (AF F) a u (rat ξ))) ∂μ = 0) : P = 0 := by
  have := compact_Q hK hKc
  obtain ⟨C, hC⟩ := bdd_of_periodic hK hKc P hPc hPp
  have hint : ∀ g : C(Q F N, ℂ), IntegrableOn (fun u => P u * g (u : Q F N)) D μ := by
    intro g
    obtain ⟨C', hC'⟩ := bdd_of_periodic hK hKc (fun u => P u * g (u : Q F N))
      (hPc.mul (g.continuous.comp continuous_quotient_mk')) (fun ξ u => by
        rw [hPp]
        congr 2
        rw [QuotientAddGroup.eq, show -(rat ξ + u) + u = -rat ξ by abel]
        exact neg_mem (AddSubgroup.subset_closure ⟨ξ, rfl⟩))
    exact integrableOn_of_bdd (hPc.mul (g.continuous.comp continuous_quotient_mk')) hC' μ D hDf

  have hvan : ∀ g ∈ Achar a hL hψ, ∫ u in D, P u * g (u : Q F N) ∂μ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ξ, rfl⟩ := hx
      exact hcoef ξ
    | zero => simp
    | add x y hx hy h1 h2 =>
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (hint x) (hint y), h1, h2, add_zero]
    | smul c x hx h =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      have e : (fun u : Fin N → AF F => P u * (c * x (u : Q F N))) = fun u => c * (P u * x (u : Q F N)) := by
        funext u; ring
      rw [e, integral_const_mul, h, mul_zero]

  have hsep : (Achar a hL hψ).SeparatesPoints := by
    intro q q' hqq'
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective q'
    have hnot : x - x' ∉ Lat F N := by
      intro h
      apply hqq'
      rw [QuotientAddGroup.eq, show -x + x' = -(x - x') by abel]
      exact neg_mem h
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ψ (-(Bd (AF F) a (x - x') (rat ξ))) ≠ 1 := by
      by_contra h
      push_neg at h
      exact hnot (mem_of_chi hann ha _ h)
    refine ⟨chiC a hL hψ ξ, ⟨chiC a hL hψ ξ, Submodule.subset_span ⟨ξ, rfl⟩, rfl⟩, ?_⟩
    intro heq
    apply hξ
    have e1 : Bd (AF F) a x (rat ξ) = Bd (AF F) a (x - x') (rat ξ) + Bd (AF F) a x' (rat ξ) := by
      rw [← Bd_add_left, sub_add_cancel]
    have h1 : chiC a hL hψ ξ (x : Q F N) = chiC a hL hψ ξ (x' : Q F N) := heq
    rw [chiC_apply, chiC_apply, e1, neg_add, AddChar.map_add_eq_mul] at h1
    have hne : ψ (-(Bd (AF F) a x' (rat ξ))) ≠ 0 := by
      intro h0; have := hψ.2.1 (-(Bd (AF F) a x' (rat ξ))); rw [h0, norm_zero] at this; exact zero_ne_one this
    calc ψ (-(Bd (AF F) a (x - x') (rat ξ)))
        = ψ (-(Bd (AF F) a (x - x') (rat ξ))) * ψ (-(Bd (AF F) a x' (rat ξ))) /
            ψ (-(Bd (AF F) a x' (rat ξ))) := by field_simp
      _ = 1 := by rw [h1, div_self hne]
  have hclos := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (Achar a hL hψ) hsep
  have hcp : ∀ ξ u, conj (P (rat ξ + u)) = conj (P u) := fun ξ u => by rw [hPp]
  let Pb : C(Q F N, ℂ) := liftC hL (fun u => conj (P u)) hcp (Complex.continuous_conj.comp hPc)
  have hmem : Pb ∈ closure ((Achar a hL hψ : Set C(Q F N, ℂ))) := by
    have : Pb ∈ (Achar a hL hψ).topologicalClosure := by rw [hclos]; exact StarSubalgebra.mem_top
    exact this
  have hint0 : ∫ u in D, P u * conj (P u) ∂μ = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
    set M := μ.real D
    have hM : 0 ≤ M := measureReal_nonneg
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hmem (ε / ((C + 1) * (M + 1)))
      (by positivity)
    have e : ∫ u in D, P u * conj (P u) ∂μ = ∫ u in D, P u * (Pb - b) (u : Q F N) ∂μ := by
      have h1 := hvan b hb
      have h2 : ∫ u in D, P u * (Pb - b) (u : Q F N) ∂μ =
          ∫ u in D, P u * Pb (u : Q F N) ∂μ - ∫ u in D, P u * b (u : Q F N) ∂μ := by
        simp only [ContinuousMap.sub_apply, mul_sub]
        exact integral_sub (hint Pb) (hint b)
      rw [h2, h1, sub_zero]
      rfl
    rw [e, zero_add]
    have hbd : ∀ u ∈ D, ‖P u * (Pb - b) (u : Q F N)‖ ≤ C * (ε / ((C + 1) * (M + 1))) := by
      intro u _
      rw [norm_mul]
      refine mul_le_mul (hC u) ?_ (norm_nonneg _) hC0
      refine le_trans (ContinuousMap.norm_coe_le_norm _ _) ?_
      rw [← dist_eq_norm]; exact hdist.le
    calc ‖∫ u in D, P u * (Pb - b) (u : Q F N) ∂μ‖
        ≤ C * (ε / ((C + 1) * (M + 1))) * M := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hDf) hbd
      _ ≤ ε := by
          rw [show C * (ε / ((C + 1) * (M + 1))) * M = ε * (C / (C + 1)) * (M / (M + 1)) by
            field_simp]
          have h1 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          have h2 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          have h3 : 0 ≤ C / (C + 1) := by positivity
          have h4 : 0 ≤ M / (M + 1) := by positivity
          nlinarith [mul_le_mul h1 h2 h4 zero_le_one]
  have hsq : ∫ u in D, ‖P u‖ ^ 2 ∂μ = 0 := by
    have e : (fun u => P u * conj (P u)) = fun u => ((‖P u‖ ^ 2 : ℝ) : ℂ) := by
      funext u; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e, integral_complex_ofReal] at hint0
    exact_mod_cast hint0
  have hInt : IntegrableOn (fun u => ‖P u‖ ^ 2) D μ := by
    haveI : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.2 hDf
    refine Integrable.mono' (integrable_const (C ^ 2)) (hPc.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u) 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => by positivity) hInt).1 hsq

  set t : Set (Fin N → AF F) := {u | P u ≠ 0} with ht
  have hto : IsOpen t := isOpen_ne_fun hPc continuous_const
  have htD : μ (t ∩ D) = 0 := by
    have h1 : (μ.restrict D) t = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      refine measure_mono_null (fun u hu => ?_) hae
      simp only [Set.mem_setOf_eq, Pi.zero_apply]
      intro h0
      exact hu (by simpa using h0)
    rwa [Measure.restrict_apply hto.measurableSet] at h1
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hcount : Countable (Lat F N) := by
    have hs : ((Lat F N : Set (Fin N → AF F))).Countable := by
      have : (Lat F N : Set (Fin N → AF F)) = Set.range (rat : (Fin N → F) → (Fin N → AF F)) := by
        ext u; simp only [SetLike.mem_coe, hL, Set.mem_range]
        exact ⟨fun ⟨ξ, h⟩ => ⟨ξ, h.symm⟩, fun ⟨ξ, h⟩ => ⟨ξ, h.symm⟩⟩
      rw [this]; exact Set.countable_range _
    exact hs.to_subtype
  have : MeasurableConstVAdd (Lat F N) (Fin N → AF F) :=
    ⟨fun c => (continuous_const.add continuous_id).measurable⟩
  have : VAddInvariantMeasure (Lat F N) (Fin N → AF F) μ :=
    ⟨fun c s _ => measure_preimage_add μ (c : Fin N → AF F) s⟩
  have hinv : ∀ g : Lat F N, g +ᵥ t = t := by
    intro g
    ext u
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [ht, Set.mem_setOf_eq]
    have := periodic_of hL hPp (-(g : Fin N → AF F)) (neg_mem g.2) u
    show P (-(g : Fin N → AF F) + u) ≠ 0 ↔ P u ≠ 0
    rw [this]
  have ht0 : μ t = 0 := hD.measure_zero_of_invariant t hinv htD
  have hte : t = ∅ := by
    by_contra hne
    exact (hto.measure_pos μ (Set.nonempty_iff_ne_empty.2 hne)).ne' ht0
  funext u
  by_contra hu
  have : u ∈ t := hu
  rw [hte] at this
  exact this
end GlobalTheory.SWQ.FZero

-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.KExpCut.dcTerms_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:48.321185+00:00
-- url     : https://prove2.me/submissions/04b63b8c-c4e8-462b-bd54-a3dc64824058

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Theorems.hex_96.hex_fb.Thm_Formalism_L2_SG_TermOp_KExpCut_setIntegral_slab
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_0d.hex_63.Thm_Formalism_L2_SG_Pf_countable_of_discrete
import Theorems.hex_4d.hex_bb.Thm_Formalism_L2_SG_Pf_exists_rightTransversal
import Theorems.hex_d9.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_measurable
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_right_K
import Theorems.hex_a8.hex_6d.Thm_Formalism_L2_SG_PoincareInHH_Cut_poinc_left_inv
import Theorems.hex_15.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_pser_right_K
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_73.hex_1a.Thm_fold_l2_bound_c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareSeriesSquareIntegrable
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
namespace Formalism.L2.SG.TermOp.KExpCut
theorem _root_.solution [SigmaFinite (Formalism.L2.SG.ProjRows.muInf X.B.I)] (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized)
    (hR : FoldReadyX X) (hFB : FundBridge X)
    (hOK : Formalism.L2.SG.WuDecay.FoldOK X u hK) (hOK' : Formalism.L2.SG.WuDecay.FoldOK X u' hK)
    (hin' : InHH X u' hK) (Dt' : Set X.B.I.GA) (hD' : IsReps X u' Dt')
    (R : Set X.B.I.GA) (hRt : IsDoubleTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') R)
    (Fs : X.B.I.GA → Set X.B.I.GA)
    (hFs : ∀ r ∈ R, IsFundamentalDomain (stab (Srat X u) (Srat X u') r) (Fs r) (X.B.I.muA X.B.μf))
    (FS : Set X.B.I.GA) (hFS : IsFundamentalDomain (Srat X u) FS (X.B.I.muA X.B.μf))
    (Ωs : cs.Cl → Set X.B.I.Ginf) (hΩ : ∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol F0 cs ρ) (Ωs ρ))
    (hWD : PhWellDef X u hK) (hWD' : PhWellDef X u' hK) (hPM : PserMeas X u' hK)
    (hDCS : DCSingle) (hSL : SlabFD F0 cs) (hRG : Regroup F0 F0' cs cs' FdN FdN' hK Dt') :
    DCTerms F0 F0' cs cs' FdN FdN' hK R Fs := by
  intro T T'
  obtain ⟨⟨F, hF⟩, Ω₀, a, hc0, h10, hT⟩ := hOK
  obtain ⟨⟨F', hF'⟩, Ω₀', a', hc0', h10', hT'⟩ := hOK'
  have hΩc : IsCompact (Ω₀ ∪ Ω₀') := hc0.union hc0'
  obtain ⟨Dt0, hDt0⟩ := Formalism.L2.SG.Pf.exists_rightTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) inf_le_left
  have hFD := (hT T).1 _ hΩc Set.subset_union_left
  have hFD' := (hT' T').1 _ hΩc Set.subset_union_right
  have hc := @fold_l2_bound_c X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
    (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar)
  have hU := hc (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') hR.2.2.2.2 inf_le_left inf_le_left
    (Ω₀ ∪ Ω₀') hΩc (Or.inl h10) a a' (Ph X u hK T) (Ph X u' hK T') hFD hFD' F F' hF hF'
    ((hT T).2 _ hΩc F hF) ((hT' T').2 _ hΩc F' hF') Dt0 Dt' hDt0 hD' R hRt Fs hFs X.B.fund hFB
  have hfin := hU.2.1
  have hPhM : Measurable (Ph X u hK T) := hFD.1
  have hPhM' : Measurable (Ph X u' hK T') := hFD'.1
  have hinv : ∀ s ∈ Srat X u, ∀ y, Ph X u hK T (s * y) = Ph X u hK T y := hFD.2.1
  have hinv' : ∀ s ∈ Srat X u', ∀ y, Ph X u' hK T' (s * y) = Ph X u' hK T' y := hFD'.2.1
  have hsum' := (hin' T' Dt' hD').1
  have : SecondCountableTopology X.B.I.GA := hR.2.1
  have : BorelSpace X.B.I.GA := hR.2.2.2.1
  have : DiscreteTopology (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) := hR.2.2.2.2
  have : Countable (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) := Formalism.L2.SG.Pf.countable_of_discrete _
  have := @muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar
  have : SigmaFinite (X.B.I.muA X.B.μf) := by unfold Formalism.MainNotions.S.AutInst.muA; infer_instance
  obtain ⟨hIntFS, hEq⟩ := hDCS X.B.I.GA (X.B.I.muA X.B.μf) (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u')
    inf_le_left inf_le_left Dt' hD' R hRt Fs hFs FS hFS (Ph X u hK T) (Ph X u' hK T') hPhM hPhM' hinv hinv' hfin
    hsum'
  have hPhMall' : PhMeas X u' hK := fun T'' => ((hT' T'').1 Ω₀' hc0' subset_rfl).1
  have hPserM : Measurable (Pser X u' hK Dt' T') := hPM hPhMall' T' Dt' hD' hsum'
  set f : X.B.I.GA → ℂ := fun x => conj (Ph X u hK T x) * Pser X u' hK Dt' T' x with hfdef
  have e2 : conj (∫ x in FS, Ph X u hK T x * conj (∑' δ : Dt', Ph X u' hK T' ((δ : X.B.I.GA) * x))
      ∂(X.B.I.muA X.B.μf)) = ∫ x in FS, f x ∂(X.B.I.muA X.B.μf) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp [f, map_mul, Pser, poinc]
  have hfm : Measurable f := (Complex.continuous_conj.measurable.comp hPhM).mul hPserM
  have hfinv : ∀ s ∈ Srat X u, ∀ y, f (s * y) = f y := by
    intro s hs y
    simp only [f]
    rw [hinv s hs y]
    congr 1
    exact poinc_left_inv (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u') Dt' hD' (Ph X u' hK T') hinv' s
      (Subgroup.mem_inf.1 hs).1 y
  have hfsupp : ∀ y, f y ≠ 0 → ∃ n h k, IsDec X u y.2 n h k := by
    intro y hy
    by_contra hn
    apply hy
    simp only [f]
    unfold Ph
    rw [dif_neg hn]
    simp
  have hfeq : f = fun x => conj (Ph X u hK T x * conj (∑' δ : Dt', Ph X u' hK T' ((δ : X.B.I.GA) * x))) := by
    funext x
    simp [f, map_mul, Pser, poinc]
  have hfint : IntegrableOn f FS (X.B.I.muA X.B.μf) := by
    rw [hfeq]
    have h1 := (Complex.conjCLE.toContinuousLinearMap).integrable_comp hIntFS
    simp only [map_mul, Complex.conj_conj] at h1 ⊢
    simp at h1
    exact h1
  obtain ⟨hIS, hSum⟩ := hSL FS hFS Ωs hΩ f hfm hfinv hfsupp hfint
  have hKm := Formalism.L2.SG.PoincareInHH.Cut.level_subgroup_measurable X hK hKL
  rw [hEq, e2, hSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hslab : ∀ (y : X.B.I.Ginf), ∀ k ∈ X.K2,
      f (y, (cs.h ρ : X.B.I.Gf) * X.xu u * k) = f (y, (cs.h ρ : X.B.I.Gf) * X.xu u) := by
    intro y k hk
    have hyk : ((y, (cs.h ρ : X.B.I.Gf) * X.xu u * k) : X.B.I.GA) =
        (y, (cs.h ρ : X.B.I.Gf) * X.xu u) * (1, k) := by
      simp
    have hn : conj (X.chi2 k) * X.chi2 k = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hK.2.2.2.2 k hk]
      simp
    simp only [f]
    rw [hyk, ph_right_K X u hK hWD T _ k hk, pser_right_K X u' hK hWD' T' Dt' _ k hk, map_mul]
    linear_combination (conj (Ph X u hK T (y, (cs.h ρ : X.B.I.Gf) * X.xu u)) *
      Pser X u' hK Dt' T' (y, (cs.h ρ : X.B.I.Gf) * X.xu u)) * hn
  have hs := setIntegral_slab X.B.I X.B.μf X.K2 hKm (Ωs ρ) ((cs.h ρ : X.B.I.Gf) * X.xu u) f hslab (hIS ρ)
  rw [← hRG Ωs hΩ T T' ρ]
  unfold slab
  rw [hs, Complex.real_smul]
  unfold Formalism.L2.SG.HidaSetting.HidaSetting.volK2
  ring
end Formalism.L2.SG.TermOp.KExpCut

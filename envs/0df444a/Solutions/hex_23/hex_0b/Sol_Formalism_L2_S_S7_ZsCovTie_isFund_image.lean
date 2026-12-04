-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovTie.isFund_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:55.0489+00:00
-- url     : https://prove2.me/submissions/97db89c8-225d-4741-900c-373677e43f11

import Definitions.hex_4d.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovSum
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovTie
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_9c.hex_e7.Thm_Formalism_IndefR_Eqv_UI_brg_isBridge
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_74.hex_fa.Thm_Formalism_L2_SG_Closed_adelic_isomorphism_statement
import Theorems.hex_4b.hex_03.Thm_Formalism_L2_S_S7_ZsCovMeas_isHaar_muV
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V)
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace Formalism.L2.S.S7.ZsCovTie
theorem _root_.solution (hc0 : ∀ v, D.s.cdScale V.rank (fr.ε v) ≠ 0)
    (μf : Measure (Formalism.IndefR.Eqv.UI.instV fr).Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
    {s : Set (Formalism.IndefR.Eqv.UI.instV fr).GA} (hsm : MeasurableSet s)
    (hs : IsFundamentalDomain (rr_GF (Formalism.IndefR.Eqv.UI.instV fr)) s ((Formalism.IndefR.Eqv.UI.instV fr).muA μf)) :
    IsFundamentalDomain (HFinIn (AF D.host.F) D.sp.cm.sig V.gram) (Formalism.IndefR.Eqv.UI.brg fr '' s)
      (ZsCovMeas.muV fr μf) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := Formalism.IndefR.Eqv.ga_facts D V
  have hH := ZsCovMeas.isHaar_muV fr hc0 μf
  have hGF : (Formalism.IndefR.Eqv.UI.brg fr) '' (Formalism.IndefR.Eqv.UI.instV fr).GFset =
      Formalism.L2.SG.AdBridge.ratHA (Formalism.IndefR.Eqv.UI.instV fr) :=
    (Formalism.L2.SG.Closed.adelic_isomorphism_statement (Formalism.IndefR.Eqv.UI.instV fr)).2.1 (Formalism.IndefR.Eqv.UI.brg fr)
      (Formalism.IndefR.Eqv.UI.brg_isBridge fr)
  have hto : ∀ γ : rr_GF (Formalism.IndefR.Eqv.UI.instV fr),
      Formalism.IndefR.Eqv.UI.brg fr (γ : (Formalism.IndefR.Eqv.UI.instV fr).GA) ∈ HFinIn (AF D.host.F) D.sp.cm.sig V.gram := by
    intro γ
    have : Formalism.IndefR.Eqv.UI.brg fr (γ : (Formalism.IndefR.Eqv.UI.instV fr).GA) ∈
        Formalism.L2.SG.AdBridge.ratHA (Formalism.IndefR.Eqv.UI.instV fr) := hGF ▸ ⟨γ, γ.2, rfl⟩
    exact this
  have hfrom : ∀ g : HFinIn (AF D.host.F) D.sp.cm.sig V.gram, ∃ γ : rr_GF (Formalism.IndefR.Eqv.UI.instV fr),
      Formalism.IndefR.Eqv.UI.brg fr (γ : (Formalism.IndefR.Eqv.UI.instV fr).GA) = (g.1 : GA D V) := by
    intro g
    have h : (g.1 : GA D V) ∈ Formalism.L2.SG.AdBridge.ratHA (Formalism.IndefR.Eqv.UI.instV fr) := g.2
    rw [← hGF] at h
    obtain ⟨γ, hγ, hγg⟩ := h
    exact ⟨⟨γ, hγ⟩, hγg⟩
  have hsm1 : ∀ (γ : rr_GF (Formalism.IndefR.Eqv.UI.instV fr)) (y : (Formalism.IndefR.Eqv.UI.instV fr).GA),
      Formalism.IndefR.Eqv.UI.brg fr (γ • y) =
        (⟨Formalism.IndefR.Eqv.UI.brg fr γ, hto γ⟩ : HFinIn (AF D.host.F) D.sp.cm.sig V.gram) • Formalism.IndefR.Eqv.UI.brg fr y := by
    intro γ y
    show Formalism.IndefR.Eqv.UI.brg fr ((γ : (Formalism.IndefR.Eqv.UI.instV fr).GA) * y) = _
    rw [map_mul]
    rfl
  have hsmul : ∀ (γ : rr_GF (Formalism.IndefR.Eqv.UI.instV fr)) (t : Set (Formalism.IndefR.Eqv.UI.instV fr).GA),
      Formalism.IndefR.Eqv.UI.brg fr '' (γ • t) =
        (⟨Formalism.IndefR.Eqv.UI.brg fr γ, hto γ⟩ : HFinIn (AF D.host.F) D.sp.cm.sig V.gram) •
          (Formalism.IndefR.Eqv.UI.brg fr '' t) := by
    intro γ t
    ext z
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨Formalism.IndefR.Eqv.UI.brg fr y, ⟨y, hy, rfl⟩, (hsm1 γ y).symm⟩
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨γ • y, ⟨y, hy, rfl⟩, hsm1 γ y⟩
  have hmuV : ∀ t, ZsCovMeas.muV fr μf (Formalism.IndefR.Eqv.UI.brg fr '' t) =
      ZsCovMeas.cdProd fr * (Formalism.IndefR.Eqv.UI.instV fr).muA μf t := by
    intro t
    rw [ZsCovMeas.muV, Measure.smul_apply, smul_eq_mul]
    congr 1
    refine ((Formalism.IndefR.Eqv.UI.brg fr).toHomeomorph.toMeasurableEquiv.map_apply _).trans ?_
    exact congrArg _ (Set.preimage_image_eq _ (Formalism.IndefR.Eqv.UI.brg fr).injective)
  refine IsFundamentalDomain.mk'' ?_ ?_ ?_ ?_
  · exact ((Formalism.IndefR.Eqv.UI.brg fr).toHomeomorph.measurableEmbedding.measurableSet_image.2 hsm).nullMeasurableSet
  · have hc := hs.ae_covers
    have h2 : ∀ᵐ z ∂(((Formalism.IndefR.Eqv.UI.instV fr).muA μf).map (Formalism.IndefR.Eqv.UI.brg fr)),
        ∃ g : HFinIn (AF D.host.F) D.sp.cm.sig V.gram, g • z ∈ Formalism.IndefR.Eqv.UI.brg fr '' s := by
      refine ((Formalism.IndefR.Eqv.UI.brg fr).toHomeomorph.measurableEmbedding.ae_map_iff).2 ?_
      filter_upwards [hc] with x hx
      obtain ⟨γ, hγ⟩ := hx
      exact ⟨⟨Formalism.IndefR.Eqv.UI.brg fr γ, hto γ⟩, γ • x, hγ, hsm1 γ x⟩
    exact Measure.ae_smul_measure h2 _
  · intro g hg
    obtain ⟨γ, hγ⟩ := hfrom g
    have hγ1 : γ ≠ 1 := by
      intro h1
      apply hg
      apply Subtype.ext
      rw [← hγ, h1]
      first | rfl | (simp; rfl)
    have hd : (Formalism.IndefR.Eqv.UI.instV fr).muA μf (γ • s ∩ (1 : rr_GF (Formalism.IndefR.Eqv.UI.instV fr)) • s) = 0 :=
      hs.aedisjoint hγ1
    rw [one_smul] at hd
    have hg' : g = ⟨Formalism.IndefR.Eqv.UI.brg fr γ, hto γ⟩ := Subtype.ext hγ.symm
    rw [hg', ← hsmul]
    show ZsCovMeas.muV fr μf (Formalism.IndefR.Eqv.UI.brg fr '' (γ • s) ∩ Formalism.IndefR.Eqv.UI.brg fr '' s) = 0
    rw [← Set.image_inter (Formalism.IndefR.Eqv.UI.brg fr).injective, hmuV, hd, mul_zero]
  · intro g
    exact (measurePreserving_mul_left (ZsCovMeas.muV fr μf) (g.1 : GA D V)).quasiMeasurePreserving
end Formalism.L2.S.S7.ZsCovTie

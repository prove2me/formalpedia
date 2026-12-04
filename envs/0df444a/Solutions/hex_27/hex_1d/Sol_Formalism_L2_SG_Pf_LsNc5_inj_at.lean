-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.inj_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:43:36.744774+00:00
-- url     : https://prove2.me/submissions/d5768caa-0093-4ca6-9a87-dfceafb5d748

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Theorems.hex_91.hex_7f.Thm_Formalism_L2_SG_Pf_LsNc5_spanLt_eq
import Theorems.hex_c7.hex_1b.Thm_Formalism_L2_SG_Pf_LsNc5_ge_mem
import Theorems.hex_3c.hex_95.Thm_Formalism_L2_SG_Pf_LsNc5_pair_of_X
import Theorems.hex_63.hex_2e.Thm_Formalism_L2_SG_Pf_LsNc5_kap_eq_parts
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_7f.Thm_Formalism_L2_SG_Pf_LsNc5_fam_span
import Theorems.hex_f0.hex_13.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ee
import Theorems.hex_eb.hex_6d.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ef
import Theorems.hex_b6.hex_6f.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ew
import Theorems.hex_97.hex_eb.Thm_Formalism_L2_SG_Pf_LsNc5_fr_fe
import Theorems.hex_c4.hex_7e.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ff
import Theorems.hex_cf.hex_ee.Thm_Formalism_L2_SG_Pf_LsNc5_fr_we
import Theorems.hex_a6.hex_88.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ze
import Theorems.hex_39.hex_27.Thm_Formalism_L2_SG_Pf_LsNc5_hJ_test
import Theorems.hex_04.hex_47.Thm_Formalism_L2_SG_Pf_LsNc5_hJa
import Theorems.hex_b0.hex_d6.Thm_Formalism_L2_SG_Pf_LsNc5_hJsub
import Theorems.hex_7a.hex_49.Thm_Formalism_L2_SG_Pf_LsNc5_hJsubl
import Theorems.hex_75.hex_56.Thm_Formalism_L2_SG_Pf_LsNc5_hJsuml
import Theorems.hex_79.hex_b0.Thm_Formalism_L2_SG_Pf_LsNc5_hJsumr
import Theorems.hex_7f.hex_f2.Thm_Formalism_L2_SG_Pf_LsNc5_hJswap
import Theorems.hex_d2.hex_11.Thm_Formalism_L2_SG_Pf_LsNc5_mulVec_split
import Theorems.hex_0d.hex_46.Thm_Formalism_L2_SG_Pf_LsNc5_span_perp
import Theorems.hex_88.hex_10.Thm_Formalism_L2_SG_Pf_LsNc5_span_recon
import Theorems.hex_3c.hex_7b.Thm_Formalism_L2_SG_Pf_Tau_t2
import Theorems.hex_db.hex_d7.Thm_Formalism_L2_SG_Pf_hJ_inUJ
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution {s s' : X.B.I.Ginf} (hs : s ∈ X.NinfU u) (hs' : s' ∈ X.NinfU u)
    (hk : kap X u s = kap X u s') : uMat (s v) = uMat (s' v) := by
  have hN : InN (X.B.I.ε v) (eV X v) (zV X u v) (uMat (s v)) := hs v
  have hN' : InN (X.B.I.ε v) (eV X v) (zV X u v) (uMat (s' v)) := hs' v
  have hU : Formalism.REAL.inUJ (X.B.I.ε v) (uMat (s v)) := (s v).2
  have hU' : Formalism.REAL.inUJ (X.B.I.ε v) (uMat (s' v)) := (s' v).2
  obtain ⟨cx, cy, cphi, cskew, cdiag⟩ := kap_eq_parts X u v hk

  have he : ∀ a, uMat (s v) *ᵥ eV X v a = uMat (s' v) *ᵥ eV X v a := by
    intro a
    have d1 := hN.1.1 a
    have d1' := hN'.1.1 a
    rw [spanLt_eq] at d1 d1'
    apply hJ_test (X.B.I.ε v) (fam X u v) (fam_span X u v)
    rintro (b | b | j | ⟨⟩) <;> simp only [fam, Sum.elim_inl, Sum.elim_inr]
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        span_perp _ _ _ _ (fun c _ => fr_ee X v b c) d1, span_perp _ _ _ _ (fun c _ => fr_ee X v b c) d1']
    · by_cases hba : b < a
      · exact cx b a hba
      · have hz : ∀ c ∈ {c : Fin D.R.rS | c.1 < a.1}, hJ (X.B.I.ε v) (fV X v b) (eV X v c) = 0 := by
          intro c hc
          rw [fr_fe, if_neg]
          rintro rfl
          exact hba hc
        rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
          span_perp _ _ _ _ hz d1, span_perp _ _ _ _ hz d1']
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        span_perp _ _ _ _ (fun c _ => fr_we X u v j c) d1, span_perp _ _ _ _ (fun c _ => fr_we X u v j c) d1']
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        span_perp _ _ _ _ (fun c _ => fr_ze X u v c) d1, span_perp _ _ _ _ (fun c _ => fr_ze X u v c) d1']
  have hzX : (uMat (s v) - 1) *ᵥ zV X u v ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS}) := hN.1.2
  have hzX' : (uMat (s' v) - 1) *ᵥ zV X u v ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS}) := hN'.1.2
  have hwX : ∀ j, (uMat (s v) - 1) *ᵥ X.wfr u v j ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS}) :=
    fun j => hN.2 _ fun a => fr_ew X u v a j
  have hwX' : ∀ j, (uMat (s' v) - 1) *ᵥ X.wfr u v j ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS}) :=
    fun j => hN'.2 _ fun a => fr_ew X u v a j
  have hX1 : ∀ x, (x ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS})) → ∀ y, (∀ c, hJ (X.B.I.ε v) y (eV X v c) = 0) →
      hJ (X.B.I.ε v) y x = 0 := fun x hx y hy => span_perp _ _ _ _ (fun c _ => hy c) hx
  have hz : uMat (s v) *ᵥ zV X u v = uMat (s' v) *ᵥ zV X u v := by
    apply hJ_test (X.B.I.ε v) (fam X u v) (fam_span X u v)
    rintro (b | b | j | ⟨⟩) <;> simp only [fam, Sum.elim_inl, Sum.elim_inr]
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ hzX _ (fr_ee X v b), hX1 _ hzX' _ (fr_ee X v b)]
    · exact cy b
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ hzX _ (fr_we X u v j), hX1 _ hzX' _ (fr_we X u v j)]
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ hzX _ (fr_ze X u v), hX1 _ hzX' _ (fr_ze X u v)]
  have hw : ∀ j, uMat (s v) *ᵥ X.wfr u v j = uMat (s' v) *ᵥ X.wfr u v j := by
    intro j
    apply hJ_test (X.B.I.ε v) (fam X u v) (fam_span X u v)
    rintro (b | b | i | ⟨⟩) <;> simp only [fam, Sum.elim_inl, Sum.elim_inr]
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ (hwX j) _ (fr_ee X v b), hX1 _ (hwX' j) _ (fr_ee X v b)]
    · exact cphi b j
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ (hwX j) _ (fr_we X u v i), hX1 _ (hwX' j) _ (fr_we X u v i)]
    · rw [mulVec_split (uMat (s v)), mulVec_split (uMat (s' v)), hJa, hJa,
        hX1 _ (hwX j) _ (fr_ze X u v), hX1 _ (hwX' j) _ (fr_ze X u v)]
  have hXfull : ∀ b a, xMat X v s b a = xMat X v s' b a := by
    intro b a
    show hJ _ _ (uMat (s v) *ᵥ eV X v a) = hJ _ _ (uMat (s' v) *ᵥ eV X v a)
    rw [he a]
  have hxX : xMat X v s' = xMat X v s := by
    ext b a
    exact (hXfull b a).symm
  have hexp : ∀ (b : Fin D.R.rS) y, hJ (X.B.I.ε v) (uMat (s v) *ᵥ eV X v b) y =
      ∑ c, star (xMat X v s c b) * hJ (X.B.I.ε v) (eV X v c) y := by
    intro b y
    conv_lhs => rw [span_recon (X.B.I.ε v) (eV X v) (fV X v) _ (fr_fe X v) (ge_mem X u v hN b)]
    rw [hJsuml]
    rfl
  obtain ⟨αm, hαm⟩ : ∃ αm : Matrix (Fin D.R.rS) (Fin D.R.rS) ℂ,
      ∀ c a, αm c a = hJ (X.B.I.ε v) (eV X v c) (uMat (s v) *ᵥ fV X v a) :=
    ⟨fun c a => hJ (X.B.I.ε v) (eV X v c) (uMat (s v) *ᵥ fV X v a), fun _ _ => rfl⟩
  have hXα : (xMat X v s)ᴴ * αm = 1 := by
    ext b a
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, hαm]
    rw [← hexp b, Formalism.L2.SG.Pf.hJ_inUJ _ hU, fr_ef]
  have hαX : αm * (xMat X v s)ᴴ = 1 := by
    rw [← Matrix.inv_eq_right_inv hXα]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hXα)
  have hαX' : αmᴴ * xMat X v s = 1 := by
    have h := congrArg Matrix.conjTranspose hXα
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at h
  have hXαh : xMat X v s * αmᴴ = 1 := by
    rw [← Matrix.inv_eq_left_inv hαX']
    exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse hαX')
  have hinv : (xMat X v s)⁻¹ = αmᴴ := Matrix.inv_eq_left_inv hαX'
  have key : ∀ w : Fin D.R.rS → ℂ, (xMat X v s)ᴴ *ᵥ w = 0 → w = 0 := by
    intro w hw
    calc w = (αm * (xMat X v s)ᴴ) *ᵥ w := by rw [hαX, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  obtain ⟨d, hd⟩ : ∃ d : Fin D.R.rS → Fin X.B.I.n → ℂ,
      ∀ a, d a = uMat (s v) *ᵥ fV X v a - uMat (s' v) *ᵥ fV X v a :=
    ⟨fun a => uMat (s v) *ᵥ fV X v a - uMat (s' v) *ᵥ fV X v a, fun _ => rfl⟩
  have hgd : ∀ x, uMat (s v) *ᵥ x = uMat (s' v) *ᵥ x → ∀ a,
      hJ (X.B.I.ε v) (uMat (s v) *ᵥ x) (d a) = 0 := by
    intro x hx a
    rw [hd a, hJsub, Formalism.L2.SG.Pf.hJ_inUJ _ hU, hx, Formalism.L2.SG.Pf.hJ_inUJ _ hU', sub_self]
  have hde : ∀ a c, hJ (X.B.I.ε v) (eV X v c) (d a) = 0 := by
    intro a
    have hXu : (xMat X v s)ᴴ *ᵥ (fun c => hJ (X.B.I.ε v) (eV X v c) (d a)) = 0 := by
      funext b
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply]
      rw [← hexp b]
      exact hgd _ (he b) a
    intro c
    exact congrFun (key _ hXu) c
  have hdz : ∀ a, hJ (X.B.I.ε v) (zV X u v) (d a) = 0 := by
    intro a
    have h := hgd _ hz a
    rw [pair_of_X X v hzX] at h
    simpa [hde a] using h
  have hdw : ∀ a j, hJ (X.B.I.ε v) (X.wfr u v j) (d a) = 0 := by
    intro a j
    have h := hgd _ (hw j) a
    rw [pair_of_X X v (hwX j)] at h
    simpa [hde a] using h
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (Fin D.R.rS) (Fin D.R.rS) ℂ,
      ∀ b a, Δ b a = hJ (X.B.I.ε v) (fV X v b) (d a) :=
    ⟨fun b a => hJ (X.B.I.ε v) (fV X v b) (d a), fun _ _ => rfl⟩
  have hdrec : ∀ a, d a = ∑ c, Δ c a • eV X v c := by
    intro a
    apply hJ_test (X.B.I.ε v) (fam X u v) (fam_span X u v)
    rintro (b | b | j | ⟨⟩) <;> simp only [fam, Sum.elim_inl, Sum.elim_inr, hJsumr]
    · rw [hde a b]
      simp [fr_ee]
    · rw [← hΔ b a]
      simp only [fr_fe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · rw [hdw a j]
      simp [fr_we]
    · rw [hdz a]
      simp [fr_ze]
  have hsk : ∀ b a, (αmᴴ * Δ) b a + (Δᴴ * αm) b a = 0 := by
    intro b a
    have h0 : hJ (X.B.I.ε v) (uMat (s' v) *ᵥ fV X v b) (uMat (s' v) *ᵥ fV X v a) = 0 := by
      rw [Formalism.L2.SG.Pf.hJ_inUJ _ hU', fr_ff]
    have e1 : ∀ c, uMat (s' v) *ᵥ fV X v c = uMat (s v) *ᵥ fV X v c - d c := by
      intro c
      rw [hd c, sub_sub_cancel]
    rw [e1 b, e1 a, hJsubl, hJsub, hJsub] at h0
    have hff : hJ (X.B.I.ε v) (uMat (s v) *ᵥ fV X v b) (uMat (s v) *ᵥ fV X v a) = 0 := by
      rw [Formalism.L2.SG.Pf.hJ_inUJ _ hU, fr_ff]
    have t1 : hJ (X.B.I.ε v) (d b) (uMat (s v) *ᵥ fV X v a) = (Δᴴ * αm) b a := by
      rw [hdrec b, hJsuml, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, hαm]
    have t2 : hJ (X.B.I.ε v) (uMat (s v) *ᵥ fV X v b) (d a) = (αmᴴ * Δ) b a := by
      rw [hdrec a, hJsumr, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, hαm, hJswap (X.B.I.ε v) (eV X v c) (uMat (s v) *ᵥ fV X v b), mul_comm]
    have t3 : hJ (X.B.I.ε v) (d b) (d a) = 0 := by
      rw [hdrec b, hJsuml]
      simp [hde a]
    rw [hff, t1, t2, t3] at h0
    linear_combination -h0
  have hNm : mMat X v s - mMat X v s' = αmᴴ * Δ := by
    unfold mMat
    rw [hxX, hinv, ← Matrix.mul_sub]
    congr 1
    ext b a
    rw [Matrix.sub_apply, hΔ, hd, hJsub]
    rfl
  have hNe : ∀ b a, (αmᴴ * Δ) b a = mMat X v s b a - mMat X v s' b a := by
    intro b a
    rw [← hNm, Matrix.sub_apply]
  have hstar : Δᴴ * αm = (αmᴴ * Δ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hskew : ∀ b a, (αmᴴ * Δ) b a + star ((αmᴴ * Δ) a b) = 0 := by
    intro b a
    have h := hsk b a
    rw [hstar, Matrix.conjTranspose_apply] at h
    exact h
  have hlt : ∀ b a : Fin D.R.rS, b < a → (αmᴴ * Δ) b a = 0 := by
    intro b a hba
    have h1 := hskew b a
    have h2 := cskew b a hba
    rw [hNe, hNe, star_sub] at h1
    rw [hNe]
    linear_combination (h1 + 2 * h2) / 2
  have hN0 : ∀ b a, (αmᴴ * Δ) b a = 0 := by
    intro b a
    rcases lt_trichotomy b a with hba | rfl | hab
    · exact hlt b a hba
    · have h1 := hskew b b
      apply Complex.ext
      · have h3 := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h3
        simp only [Complex.zero_re]
        linarith
      · rw [hNe, Complex.sub_im, cdiag b, sub_self, Complex.zero_im]
    · have h1 := hskew b a
      rw [hlt a b hab, star_zero, add_zero] at h1
      exact h1
  have hΔ0 : Δ = 0 := by
    have hz0 : αmᴴ * Δ = 0 := Matrix.ext fun b a => by rw [hN0 b a]; rfl
    calc Δ = (xMat X v s * αmᴴ) * Δ := by rw [hXαh, Matrix.one_mul]
      _ = xMat X v s * (αmᴴ * Δ) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hz0, Matrix.mul_zero]
  have hf : ∀ a, uMat (s v) *ᵥ fV X v a = uMat (s' v) *ᵥ fV X v a := by
    intro a
    have h0 : d a = 0 := by
      rw [hdrec a]
      simp [hΔ0]
    rw [hd a] at h0
    exact sub_eq_zero.1 h0
  have hall : ∀ i, uMat (s v) *ᵥ fam X u v i = uMat (s' v) *ᵥ fam X u v i := by
    rintro (b | b | j | ⟨⟩) <;> simp only [fam, Sum.elim_inl, Sum.elim_inr]
    exacts [he b, hf b, hw j, hz]
  exact Matrix.toLin'.injective (LinearMap.ext_on_range (fam_span X u v) fun i => by
    simpa [Matrix.toLin'_apply] using hall i)
end Formalism.L2.SG.Pf.LsNc5

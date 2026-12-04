-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.jacExGoodN_of_hpkEx_of_pFrame_of_haarCorr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:16:54.607649+00:00
-- url     : https://prove2.me/submissions/10f38c33-ba69-4c36-8b0c-5ba7c5733ad0

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarOnSkOfB
import Theorems.hex_cd.hex_7f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_uMat_ujOf
import Theorems.hex_2e.hex_49.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_inUJ_conj
import Theorems.hex_e4.hex_7c.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_coordSc_qOf
import Theorems.hex_2b.hex_f4.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_qOf_coordSc
import Theorems.hex_31.hex_8d.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_bcWeight_zero
import Theorems.hex_0e.hex_ae.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_haarOn_sk_of_b
import Theorems.hex_68.hex_b6.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_gv_diag_eq
import Theorems.hex_66.hex_31.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_psiP_mul_B
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_3a.hex_de.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_closedEmbedding
import Theorems.hex_d2.hex_5c.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_exists
import Theorems.hex_40.hex_8d.Thm_Formalism_FourierDecayAlt_P_weyl_haar_exists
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
theorem _root_.solution (hH : HpkEx) (hP : PFrame) (hHC : HaarCorr) (hZB : ZBig) (hBM : BigMem) (hW : CoordW)
    (hSec : SecWb) : JacExGoodN := by
  intro r k ε e z z' T T' sc hF hG hsc
  obtain ⟨P, hPJ, hPdet, hPe, zH, zH', hzH, hzH', hPz, hPz', hTz, hTz'⟩ := hP r k ε e z z' T T' hF hG
  have hT : 0 < Formalism.QuantumDeterminants.Tz k r zH := by rw [hTz]; exact hF.T_pos
  have hT' : 0 < Formalism.QuantumDeterminants.Tz k r zH' := by rw [hTz']; exact hF.T'_pos
  obtain ⟨μsec, hμ⟩ := hSec k r zH zH' hF.k_pos hzH hzH' hT hT'
  let μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun ζ =>
    if Formalism.QuantumDeterminants.Tz k r zH * Formalism.QuantumDeterminants.Tz k r zH' < Complex.normSq ζ then μsec ζ else 1
  have hμs : Formalism.QuantumDeterminants.IsSection k r zH zH' μs := by
    refine ⟨fun i j => (hμ.1 i j).congr fun ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have hζ' : Formalism.QuantumDeterminants.Tz k r zH * Formalism.QuantumDeterminants.Tz k r zH' < Complex.normSq ζ := hζ
      simp only [μs, if_pos hζ']
    · simp only [μs, if_pos hζ]
      exact hμ.2 ζ hζ
  have hU : ∀ ζ, (μs ζ)ᴴ * Formalism.QuantumDeterminants.Hb k * μs ζ = Formalism.QuantumDeterminants.Hb k := by
    intro ζ
    by_cases hζ : Formalism.QuantumDeterminants.Tz k r zH * Formalism.QuantumDeterminants.Tz k r zH' < Complex.normSq ζ
    · simp only [μs, if_pos hζ]; exact (hμ.2 ζ hζ).1
    · simp only [μs, if_neg hζ, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hMuj : ∀ q : (Fin r → ℂ) × ℂ, (∀ a, q.1 a ≠ 0) →
      Formalism.REAL.inUJ ε (P * Formalism.QuantumDeterminants.bigCell k r q.1 (μs q.2) * P⁻¹) := fun q hq =>
    inUJ_conj hPJ hPdet (hBM k r q.1 (μs q.2) hq (hU q.2))
  let h0 : (Fin (r + 1) → ℂ) → Formalism.REAL.UJ ε := fun c =>
    if hc : ∀ a, (qOf r sc c).1 a ≠ 0 then ujOf _ (hMuj (qOf r sc c) hc) else 1
  have hsc' : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hh0 : ∀ q : (Fin r → ℂ) × ℂ, (∀ a, q.1 a ≠ 0) →
      uMat (h0 (coordSc r sc q)) = P * Formalism.QuantumDeterminants.bigCell k r q.1 (μs q.2) * P⁻¹ := by
    intro q hq
    have hq' : ∀ a, (qOf r sc (coordSc r sc q)).1 a ≠ 0 := by rw [qOf_coordSc r hsc]; exact hq
    simp only [h0, dif_pos hq', uMat_ujOf, qOf_coordSc r hsc]
  refine ⟨h0, ?_, ?_⟩
  ·
    intro c hc
    have hq1 : ∀ a, (qOf r sc c).1 a ≠ 0 := fun a =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hsc')) (hc.1 _)
    have hζ : Formalism.QuantumDeterminants.Tz k r zH * Formalism.QuantumDeterminants.Tz k r zH' < Complex.normSq (qOf r sc c).2 := by
      have h2 := hc.2
      rw [gv_diag_eq] at h2
      rw [hTz, hTz']
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨_, h3⟩ | ⟨h3, _⟩
      · show T * T' < Complex.normSq (c (Fin.last r)); linarith
      · exact absurd h3 (not_lt.2 (sq_nonneg _))
    have he0 := hh0 (qOf r sc c) hq1
    rw [coordSc_qOf r hsc] at he0
    show Zhat ε (famSc sc e z) (famSc sc e z') (uMat (h0 c)) = Matrix.diagonal c
    rw [he0, (hZB r k ε e z z' zH zH' P sc hPJ hPdet hPe hzH hzH' hPz hPz' hsc μs hμs (qOf r sc c) hq1 hζ).2,
      coordSc_qOf r hsc]
  · intro μS μS' hS hS'
    obtain ⟨μW0, hW0⟩ := Formalism.FourierDecayAlt.P.weyl_haar_exists k r zH hzH hT
    obtain ⟨μW0', hW0'⟩ := Formalism.FourierDecayAlt.P.weyl_haar_exists k r zH' hzH' hT'
    obtain ⟨μN0, hN0⟩ := Formalism.FourierDecayAlt.P.unipotent_haar_exists k r
    have hWs := haarOn_sk_of_b hW0
    have hWs' := haarOn_sk_of_b hW0'
    have hN := haarOn_sk_of_b hN0
    obtain ⟨hGm, hC1⟩ := hHC r k ε e z zH P hPJ hPdet hPe hzH hPz hT hF.k_pos
    obtain ⟨-, hC2⟩ := hHC r k ε e z' zH' P hPJ hPdet hPe hzH' hPz' hT' hF.k_pos
    obtain ⟨c1, hc1, hm1⟩ := hC1 μW0 μN0 hWs hN μS hS
    obtain ⟨c2, hc2, hm2⟩ := hC2 μW0' μN0 hWs' hN μS' hS'
    obtain ⟨K, hK, hForm⟩ := hH k r zH zH' hF.k_pos hzH hzH' hT hT' _ μW0 μW0' μN0 hGm hWs hWs' hN μs hμs
    obtain ⟨κ, hκ, hCW⟩ := hW r k T T' sc hF.k_pos hF.T_pos hF.T'_pos hsc
    refine ⟨K * κ / (c1 * c2), by positivity, fun φ hφ => ?_⟩
    have hme : MeasurableEmbedding (psiP (ε := ε) P) :=
      (Formalism.FourierDecayAlt.P.HaarUniquenessConjugation.phi_closedEmbedding (ε := ε) (P := P) Formalism.REAL.uJEmb hPdet).measurableEmbedding
    let φh : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞ := Function.extend (psiP (ε := ε) P) φ 0
    have hφh : Measurable φh := hme.measurable_extend hφ measurable_const
    have hext : ∀ u, φh (psiP P u) = φ u := fun u => hme.injective.extend_apply φ 0 u
    have hL : ∫⁻ x, φ x ∂(Formalism.REAL.muG ε) = ∫⁻ x, φh x ∂((Formalism.REAL.muG ε).map (psiP P)) := by
      rw [hme.lintegral_map]; simp only [hext]
    have hne1 : ENNReal.ofReal c1 ≠ 0 := (ENNReal.ofReal_pos.2 hc1).ne'
    have hne2 : ENNReal.ofReal c2 ≠ 0 := (ENNReal.ofReal_pos.2 hc2).ne'
    have hmu1 : Formalism.MainNotions.S.muS μW0 μN0 = (ENNReal.ofReal c1)⁻¹ • μS.map (psiP P) := by
      rw [hm1, smul_smul, ENNReal.inv_mul_cancel hne1 ENNReal.ofReal_ne_top, one_smul]
    have hmu2 : Formalism.MainNotions.S.muS μW0' μN0 = (ENNReal.ofReal c2)⁻¹ • μS'.map (psiP P) := by
      rw [hm2, smul_smul, ENNReal.inv_mul_cancel hne2 ENNReal.ofReal_ne_top, one_smul]
    rw [hL, hForm φh hφh, hTz, hTz', hmu1, hmu2]
    let F : (Fin (r + 1) → ℂ) → ℝ≥0∞ := fun c => ∫⁻ s, ∫⁻ s', φ (s * h0 c * s'⁻¹) ∂μS' ∂μS
    have hpt : ∀ q : (Fin r → ℂ) × ℂ, ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q) *
        ∫⁻ s, ∫⁻ s', φh (fun i j => (Matrix.of s * Formalism.QuantumDeterminants.bigCell k r q.1 (μs q.2) * (Matrix.of s')⁻¹) i j)
          ∂((ENNReal.ofReal c2)⁻¹ • μS'.map (psiP P)) ∂((ENNReal.ofReal c1)⁻¹ • μS.map (psiP P)) =
        ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q) *
          ((ENNReal.ofReal c1)⁻¹ * ((ENNReal.ofReal c2)⁻¹ * F (coordSc r sc q))) := by
      intro q
      by_cases hq : ∀ a, q.1 a ≠ 0
      · congr 1
        simp_rw [lintegral_smul_measure, hme.lintegral_map]
        rw [smul_eq_mul]
        congr 1
        simp_rw [smul_eq_mul]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hne2)]
        congr 1
        refine lintegral_congr fun u => lintegral_congr fun u' => ?_
        rw [psiP_mul_B hPdet u u' _ (h0 (coordSc r sc q)) (hh0 q hq), hext]
      · push_neg at hq
        obtain ⟨a, ha⟩ := hq
        rw [bcWeight_zero T T' q a ha, ENNReal.ofReal_zero, zero_mul, zero_mul]
    rw [lintegral_congr hpt]
    have hrearr : ∀ q : (Fin r → ℂ) × ℂ, ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q) *
        ((ENNReal.ofReal c1)⁻¹ * ((ENNReal.ofReal c2)⁻¹ * F (coordSc r sc q))) =
        ((ENNReal.ofReal c1)⁻¹ * (ENNReal.ofReal c2)⁻¹) *
          (ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q) * F (coordSc r sc q)) := fun q => by ring
    rw [lintegral_congr hrearr, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hne1)
      (ENNReal.inv_ne_top.2 hne2)), hCW F]
    have hC0 : 0 ≤ K * κ / (c1 * c2) := by positivity
    simp only [F]
    have hpt2 : ∀ c, ENNReal.ofReal (K * κ / (c1 * c2) * wtLoc k T T' c) *
        ∫⁻ s, ∫⁻ s', φ (s * h0 c * s'⁻¹) ∂μS' ∂μS =
        ENNReal.ofReal (K * κ / (c1 * c2)) *
          (ENNReal.ofReal (wtLoc k T T' c) * ∫⁻ s, ∫⁻ s', φ (s * h0 c * s'⁻¹) ∂μS' ∂μS) := fun c => by
      rw [ENNReal.ofReal_mul hC0, mul_assoc]
    rw [lintegral_congr hpt2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hc1.le,
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hne1) (Or.inl ENNReal.ofReal_ne_top)]
    ring
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL

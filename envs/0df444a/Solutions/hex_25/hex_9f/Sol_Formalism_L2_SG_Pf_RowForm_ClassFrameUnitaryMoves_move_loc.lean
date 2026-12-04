-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.move_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:05.718762+00:00
-- url     : https://prove2.me/submissions/2e38886e-0813-44fb-8185-2d1450714fbf

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_f0.hex_da.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_uMat_mul_
import Theorems.hex_b9.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_uMat_inv_mul_
import Theorems.hex_7d.hex_40.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_cancel_
import Theorems.hex_29.hex_f5.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_hJ_adj
import Theorems.hex_f7.hex_81.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_fix_inv
import Theorems.hex_d8.hex_5a.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_fam_fix
import Theorems.hex_bc.hex_63.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_tri
import Theorems.hex_f9.hex_c3.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_tri_adj
import Theorems.hex_06.hex_cf.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_Dl_full
import Theorems.hex_76.hex_89.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xPr_move
import Theorems.hex_fd.hex_0d.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xUn_move
import Theorems.hex_92.hex_93.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xPr_perp
import Theorems.hex_b0.hex_82.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xUn_perp
import Theorems.hex_4b.hex_45.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_pair_na
import Theorems.hex_f7.hex_15.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_eN_unitary
import Theorems.hex_c3.hex_27.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_wCoord_fix
import Theorems.hex_b5.hex_73.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_wCoord_N
import Theorems.hex_1f.hex_ac.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_perp_fix
import Theorems.hex_75.hex_04.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_wm_unitary
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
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
import Theorems.hex_68.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_cs
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_left
import Theorems.hex_62.hex_1b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_right
import Theorems.hex_cd.hex_27.Thm_Formalism_L2_SG_RealObj_SpanPreservation_inN_inv
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
theorem _root_.solution (A B : PtRepPf.Fr ε r k) (i0 i0' : Fin k) (γ nn a nn' a' : Formalism.REAL.UJ ε)
    (hn : InN ε A.e A.z (uMat nn)) (hn' : InN ε B.e B.z (uMat nn'))
    (hae : ∀ c, uMat a *ᵥ A.e c = A.e c) (haf : ∀ c, uMat a *ᵥ A.fd c = A.fd c) (haz : uMat a *ᵥ A.z = A.z)
    (hae' : ∀ c, uMat a' *ᵥ B.e c = B.e c) (haf' : ∀ c, uMat a' *ᵥ B.fd c = B.fd c)
    (haz' : uMat a' *ᵥ B.z = B.z) (H H' : Matrix (Fin k) (Fin k) ℂ)
    (hD : IsDFrame ε (fam A.e A.z) (fam B.e B.z) (uMat γ) (uMat γ⁻¹) A.wb B.wb i0 i0' H H') :
    IsDFrame ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹))
      (uMat ((nn * a * γ * a'⁻¹ * nn'⁻¹)⁻¹)) A.wb B.wb i0 i0' (wm ε A.wb (uMat a) * H)
      (wm ε B.wb (uMat a') * H') := by
  obtain ⟨hH, hH', hN1, hN2, hU0⟩ := hD
  have haF : ∀ b, uMat a *ᵥ fam A.e A.z b = fam A.e A.z b := fam_fix hae haz
  have haF' : ∀ b, uMat a' *ᵥ fam B.e B.z b = fam B.e B.z b := fam_fix hae' haz'
  have haiF : ∀ b, uMat a⁻¹ *ᵥ fam A.e A.z b = fam A.e A.z b := fun b => fix_inv a (haF b)
  have haiF' : ∀ b, uMat a'⁻¹ *ᵥ fam B.e B.z b = fam B.e B.z b := fun b => fix_inv a' (haF' b)
  obtain ⟨Q, hQt, hQd, hQ⟩ := tri A.e A.z (uMat nn⁻¹)
    (Formalism.L2.SG.RealObj.SpanPreservation.inN_inv ε A.e A.z (uMat nn) (uMat nn⁻¹) (uMat_inv_mul_ nn) hn).1
  obtain ⟨Q', hQt', hQd', hQ'⟩ := tri B.e B.z (uMat nn'⁻¹)
    (Formalism.L2.SG.RealObj.SpanPreservation.inN_inv ε B.e B.z (uMat nn') (uMat nn'⁻¹) (uMat_inv_mul_ nn') hn').1
  obtain ⟨Qn, -, -, hQn⟩ := tri A.e A.z (uMat nn) hn.1
  obtain ⟨Qn', -, -, hQn'⟩ := tri B.e B.z (uMat nn') hn'.1
  have hWa := wm_unitary A a hae haz
  have hWa' := wm_unitary B a' hae' haz'

  have hG2f : ∀ b, uMat (nn * a * γ * a'⁻¹ * nn'⁻¹) *ᵥ fam B.e B.z b =
      uMat nn *ᵥ (uMat a *ᵥ ∑ c, Q' c b • (uMat γ *ᵥ fam B.e B.z c)) := fun b => by
    simp only [uMat_mul_, ← mulVec_mulVec, hQ', mulVec_sum, mulVec_smul, haiF']
  have hZ2 : Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹)) =
      Qᴴ * Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ) * Q' := by
    ext i j
    show hJ ε (fam A.e A.z i) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹) *ᵥ fam B.e B.z j) = _
    rw [hG2f, pair_na A.e A.z nn a Q hQ haF]
    simp only [PtRepPf.hJ_sum_right, PtRepPf.hJ_smul_right, Matrix.mul_apply, conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      simp only [Formalism.L2.SG.RealObj.Zhat]; ring
  obtain ⟨hcol, hrow, hdetZ⟩ := tri_adj (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) Q Q' hQt hQd hQt' hQd'
  have hdet : Formalism.L2.SG.RealObj.Dl (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹))) (r + 1) =
      Formalism.L2.SG.RealObj.Dl (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) (r + 1) := by
    rw [Dl_full, Dl_full, hZ2, hdetZ]

  have hxPr : xPr (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹)))
      (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹)) (fam B.e B.z) =
      uMat nn *ᵥ (uMat a *ᵥ xPr (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) (uMat γ) (fam B.e B.z)) :=
    xPr_move _ _ Q' _ _ _ _ _ hG2f (by rw [hZ2]; exact hcol)
  have hwc1 : wCoord ε A.wb (xPr (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹)))
      (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹)) (fam B.e B.z)) =
      wm ε A.wb (uMat a) *ᵥ wCoord ε A.wb (xPr (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) (uMat γ) (fam B.e B.z)) := by
    rw [hxPr, wCoord_N A _ hn (perp_fix A a hae (fun c => xPr_perp A.e A.z _ _ c)), wCoord_fix A _ hae haf haz]

  have hg2inv : (nn * a * γ * a'⁻¹ * nn'⁻¹)⁻¹ = nn' * a' * γ⁻¹ * a⁻¹ * nn⁻¹ := by group
  have hinv : ∀ x, uMat ((nn * a * γ * a'⁻¹ * nn'⁻¹)⁻¹) *ᵥ x =
      uMat nn' *ᵥ (uMat a' *ᵥ (uMat γ⁻¹ *ᵥ (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ x)))) := fun x => by
    rw [hg2inv]
    simp only [uMat_mul_, ← mulVec_mulVec]
  have hxUn : uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ
      xUn (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹))) (fam A.e A.z)) =
      xUn (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) (fam A.e A.z) :=
    xUn_move _ _ Q _ _ _ hQ haiF (by rw [hZ2]; exact hrow)
  have hwc2 : wCoord ε B.wb (uMat ((nn * a * γ * a'⁻¹ * nn'⁻¹)⁻¹) *ᵥ
      xUn (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat (nn * a * γ * a'⁻¹ * nn'⁻¹))) (fam A.e A.z)) =
      wm ε B.wb (uMat a') *ᵥ wCoord ε B.wb (uMat γ⁻¹ *ᵥ xUn (Zhat ε (fam A.e A.z) (fam B.e B.z) (uMat γ)) (fam A.e A.z)) := by
    rw [hinv, hxUn, wCoord_N B _ hn' (perp_fix B a' hae' (fun c => xUn_perp _ B.e B.z γ c)),
      wCoord_fix B _ hae' haf' haz']

  have hgrp : nn * a * γ * a'⁻¹ * nn'⁻¹ * nn' * a' = nn * a * γ := by group
  have hmv : ∀ v, uMat (nn * a * γ * a'⁻¹ * nn'⁻¹) *ᵥ (uMat nn' *ᵥ (uMat a' *ᵥ v)) =
      uMat nn *ᵥ (uMat a *ᵥ (uMat γ *ᵥ v)) := fun v => by
    have h := congrArg (fun g => uMat g *ᵥ v) hgrp
    simp only [uMat_mul_, ← mulVec_mulVec] at h ⊢
    exact h
  refine ⟨(Matrix.unitaryGroup (Fin k) ℂ).mul_mem hWa hH, (Matrix.unitaryGroup (Fin k) ℂ).mul_mem hWa' hH', ?_, ?_, ?_⟩
  · rw [hdet, hwc1, ← mulVec_smul, eN_unitary _ hWa, ← mulVec_smul, ← mulVec_mulVec, hN1]
  · rw [hdet, hwc2, ← mulVec_smul, eN_unitary _ hWa', ← mulVec_smul, ← mulVec_mulVec, hN2]
  · intro y hya hyb
    have hy0a : ∀ c, hJ ε (fam A.e A.z c) (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ y)) = 0 := by
      intro c
      rw [hJ_adj, inv_inv, haF c, hJ_adj, inv_inv, hQn c, PtRepPf.hJ_sum_left]
      exact Finset.sum_eq_zero fun d _ => by rw [PtRepPf.hJ_smul_left, hya d, mul_zero]
    have hy0b : ∀ b, hJ ε (uMat γ *ᵥ fam B.e B.z b) (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ y)) = 0 := by
      intro b
      rw [hJ_adj, inv_inv, hJ_adj, inv_inv, ← hmv, haF' b, hQn' b, mulVec_sum, PtRepPf.hJ_sum_left]
      exact Finset.sum_eq_zero fun c _ => by rw [mulVec_smul, PtRepPf.hJ_smul_left, hyb c, mul_zero]
    have hperp0 : ∀ c, hJ ε (B.e c) (uMat γ⁻¹ *ᵥ (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ y))) = 0 := fun c => by
      rw [hJ_adj, inv_inv, ← PtRepPf.fam_cs B.e B.z c]
      exact hy0b _
    have hperpA : ∀ c, hJ ε (A.e c) (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ y)) = 0 := fun c => by
      rw [← PtRepPf.fam_cs A.e A.z c]
      exact hy0a _
    have hyy : y = uMat nn *ᵥ (uMat a *ᵥ (uMat a⁻¹ *ᵥ (uMat nn⁻¹ *ᵥ y))) := by
      rw [cancel_ a, cancel_ nn]
    have hWW : ∀ v, star (wm ε B.wb (uMat a')) *ᵥ (wm ε B.wb (uMat a') *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').1 hWa', one_mulVec]
    conv_rhs => rw [hyy]
    rw [wCoord_N A _ hn (perp_fix A a hae hperpA), wCoord_fix A _ hae haf haz, hinv,
      wCoord_N B _ hn' (perp_fix B a' hae' hperp0), wCoord_fix B _ hae' haf' haz', star_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, hWW, hU0 _ hy0a hy0b]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ThSomePf.detG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:58.849341+00:00
-- url     : https://prove2.me/submissions/96ac008f-4439-42c9-8d96-75526d5a7049

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
import Theorems.hex_7e.hex_7f.Thm_Formalism_L2_SG_Pf_ThSomePf_det_diag_mul
import Theorems.hex_53.hex_eb.Thm_Formalism_L2_SG_Pf_ThSomePf_firstProj_det_corner
import Theorems.hex_5a.hex_02.Thm_Formalism_L2_SG_Pf_ThSomePf_secondProj_det_corner
import Theorems.hex_f9.hex_a1.Thm_Formalism_L2_SG_Pf_ThSomePf_blkMod_comps
import Theorems.hex_10.hex_c8.Thm_Formalism_L2_SG_Pf_ThSomePf_exists_k
import Theorems.hex_73.hex_9e.Thm_Formalism_L2_SG_Pf_ThSomePf_leadMinor_top
import Theorems.hex_ab.hex_2c.Thm_Formalism_L2_SG_Pf_ThSomePf_leadMinor_r
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_91.hex_fc.Thm_Formalism_L2_SG_Pf_AtPt_yP_ne
import Theorems.hex_8c.hex_7a.Thm_Formalism_L2_SG_Pf_ScalKindPf_dmin_eq
import Theorems.hex_19.hex_88.Thm_Formalism_L2_SG_Pf_ScalKindPf_sgnL_ne
import Theorems.hex_b1.hex_ca.Thm_Formalism_L2_SG_Pf_ScalKindPf_sgnL_succ
import Theorems.hex_4b.hex_9d.Thm_Formalism_L2_SG_Pf_dmin_top
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_36.hex_be.Thm_Formalism_MainNotions_BridgeLemma_ptMat_det_ne
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_b1.hex_4d.Thm_PI_ProdFormulaE_Base_nontrivial
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
set_option maxHeartbeats 1600000
namespace Formalism.L2.SG.Pf.ThSomePf
theorem _root_.solution (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word) (p : PlF D) (g : Loc.SplitG (M p).L)
    (hsM : (M p).split = some g) {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} (w : Point D.host.E (D.R.rS + 1))
    (hc : IsInCell (ZhatOM (ZhatL (lf D F0) F')) w) :
    IsUnit (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') +
      cornerM p (cornerSh δ (D.mem u).A.T (D.mem u').A.T p w)).det := by
  have hsp := (hA p).2.2.2.2.2
  rw [hsM] at hsp
  rcases hsD : (D.s.atP p).split with _ | sg
  · rw [hsD] at hsp; exact hsp.elim
  rw [hsD] at hsp
  obtain ⟨hge, hgq⟩ := hsp
  have hq : (sg.q : (D.s.atP p).Fp) ≠ 0 := fun h => sg.q_irr.ne_zero (Subtype.ext h)
  haveI := (D.s.atP p).char0
  haveI : Nontrivial (D.s.atP p).Ep := PI.ProdFormulaE.Base.nontrivial (D.s.atP p)
  have key : ∀ y : (D.s.atP p).Ep, p1 sg.e y ≠ 0 → p2 sg.e y ≠ 0 → IsUnit y := fun y h1 h2 => by
    have hu : IsUnit (sg.e y) := Prod.isUnit_iff.2 ⟨isUnit_iff_ne_zero.2 h1, isUnit_iff_ne_zero.2 h2⟩
    have := hu.map sg.e.symm
    rwa [AlgEquiv.symm_apply_apply] at this

  have hr := Formalism.L2.SG.Pf.ScalKindPf.dmin_eq hc D.R.rS (Nat.le_succ _)
  have hr1 := Formalism.L2.SG.Pf.ScalKindPf.dmin_eq hc (D.R.rS + 1) le_rfl
  rw [Formalism.L2.SG.Pf.ScalKindPf.sgnL_succ] at hr1
  rw [leadMinor_r] at hr
  rw [leadMinor_top] at hr1
  generalize ZhatL (lf D F0) F' = Z at hr hr1 ⊢
  have hs := Formalism.L2.SG.Pf.ScalKindPf.sgnL_ne (D := D) D.R.rS
  have hpt : Dmin w (D.R.rS + 1) ≠ 0 := by
    rw [Formalism.L2.SG.Pf.dmin_top]; exact Formalism.MainNotions.BridgeLemma.ptMat_det_ne w
  have hdetZ : Z.det ≠ 0 := fun h => hpt (by rw [hr1, h, mul_zero])

  have hcfl : cf (⟨δ, M, hA⟩ : LocDat D) p (Fin.last D.R.rS) = 1 := by simp [cf]
  set P := ∏ a : Fin D.R.rS, cf (⟨δ, M, hA⟩ : LocDat D) p (Fin.castSucc a) with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => by
    simp only [cf]; exact pow_ne_zero _ (inv_ne_zero (yP_ne _ p))

  have v1 : ∀ c : (D.s.atP p).Ep,
      p1 sg.e (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p Z + cornerM p c).det =
        ((sg.q : (D.s.atP p).Fp)⁻¹) ^ (D.R.rS + 1) * (P ^ 2 * (((p1 sg.e).comp (D.s.atP p).ιE) Z.det +
          ((((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) + (sg.q : (D.s.atP p).Fp) * p1 sg.e c) *
            ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det)) := by
    intro c
    rw [firstProj_det_corner hA u u' p g hsM sg hge hgq Z c]
    have h := det_diag_mul (cf (⟨δ, M, hA⟩ : LocDat D) p) (Z.map ((p1 sg.e).comp (D.s.atP p).ιE))
      ((((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) + (sg.q : (D.s.atP p).Fp) * p1 sg.e c)
    simp only [Matrix.map_apply] at h
    have hd1 : (Z.map ((p1 sg.e).comp (D.s.atP p).ιE)).det = ((p1 sg.e).comp (D.s.atP p).ιE) Z.det := (RingHom.map_det ((p1 sg.e).comp (D.s.atP p).ιE) Z).symm
    have hd1s : ((Z.map ((p1 sg.e).comp (D.s.atP p).ιE)).submatrix Fin.castSucc Fin.castSucc).det = ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det :=
      (RingHom.map_det ((p1 sg.e).comp (D.s.atP p).ιE) _).symm
    rw [h, hcfl, hd1, hd1s, ← hPdef]
    ring
  have v2 : ∀ c : (D.s.atP p).Ep,
      p2 sg.e (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p Z + cornerM p c).det =
        (-(sg.q : (D.s.atP p).Fp)⁻¹) ^ (D.R.rS + 1) * (P ^ 2 * (((p2 sg.e).comp (D.s.atP p).ιE) Z.det +
          ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) - (sg.q : (D.s.atP p).Fp) * p2 sg.e c) *
            ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det)) := by
    intro c
    rw [secondProj_det_corner hA u u' p g hsM sg hge hgq Z c]
    have h := det_diag_mul (cf (⟨δ, M, hA⟩ : LocDat D) p) (Z.map ((p2 sg.e).comp (D.s.atP p).ιE)).transpose
      ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) - (sg.q : (D.s.atP p).Fp) * p2 sg.e c)
    simp only [Matrix.transpose_apply, Matrix.map_apply] at h
    have hd2 : (Z.map ((p2 sg.e).comp (D.s.atP p).ιE)).transpose.det = ((p2 sg.e).comp (D.s.atP p).ιE) Z.det := by
      rw [Matrix.det_transpose]; exact (RingHom.map_det ((p2 sg.e).comp (D.s.atP p).ιE) Z).symm
    have hd2s : ((Z.map ((p2 sg.e).comp (D.s.atP p).ιE)).transpose.submatrix Fin.castSucc Fin.castSucc).det =
        ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [← Matrix.transpose_submatrix, Matrix.det_transpose]; exact (RingHom.map_det ((p2 sg.e).comp (D.s.atP p).ιE) _).symm
    rw [h, hcfl, hd2, hd2s, ← hPdef]
    ring
  have hqi : ((sg.q : (D.s.atP p).Fp)⁻¹) ^ (D.R.rS + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hq)
  have hqi' : (-(sg.q : (D.s.atP p).Fp)⁻¹) ^ (D.R.rS + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hq))
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero _ hP
  by_cases hD : Dmin w D.R.rS = 0
  · have hcs : cornerSh δ (D.mem u).A.T (D.mem u').A.T p w = 0 := by unfold cornerSh; rw [if_pos hD]
    have hDr : (Z.submatrix Fin.castSucc Fin.castSucc).det = 0 := by
      rw [hr] at hD; exact (mul_eq_zero.1 hD).resolve_left hs
    rw [hcs]
    refine key _ ?_ ?_
    · rw [v1, hDr]
      simp only [map_zero, mul_zero, add_zero]
      exact mul_ne_zero hqi (mul_ne_zero hP2 ((map_ne_zero ((p1 sg.e).comp (D.s.atP p).ιE)).2 hdetZ))
    · rw [v2, hDr]
      simp only [map_zero, mul_zero, add_zero]
      exact mul_ne_zero hqi' (mul_ne_zero hP2 ((map_ne_zero ((p2 sg.e).comp (D.s.atP p).ιE)).2 hdetZ))
  · have hDr : (Z.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := fun h => hD (by rw [hr, h, mul_zero])
    have hζZ : Z.det = zetaOf w * (Z.submatrix Fin.castSucc Fin.castSucc).det := by
      unfold zetaOf
      rw [hr1, hr, mul_div_mul_left _ _ hs, div_mul_cancel₀ _ hDr]
    obtain ⟨b1, b2⟩ := blkMod_comps (δ := δ) p sg hsD (D.mem u).A.T (D.mem u').A.T (zetaOf w)
    obtain ⟨k, hk1, hk2⟩ := exists_k (p1 sg.e (blkMod δ (D.mem u).A.T (D.mem u').A.T p (D.R.rS + 1) 1 (zetaOf w)))
      (p2 sg.e (blkMod δ (D.mem u).A.T (D.mem u').A.T p (D.R.rS + 1) 1 (zetaOf w)))
    have hex : ∃ k : Fin 3, IsUnit (blkMod δ (D.mem u).A.T (D.mem u').A.T p (D.R.rS + 1) 1 (zetaOf w) +
        (((k : Fin 3) : ℕ) : (D.s.atP p).Ep)) := by
      refine ⟨k, key _ ?_ ?_⟩
      · rw [map_add (p1 sg.e), map_natCast (p1 sg.e)]; exact hk1
      · rw [map_add (p2 sg.e), map_natCast (p2 sg.e)]; exact hk2
    have hcs : cornerSh δ (D.mem u).A.T (D.mem u').A.T p w = (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Ep) := by
      unfold cornerSh nSh; rw [if_neg hD, dif_pos hex]
    have hu := hex.choose_spec
    have hu1 : p1 sg.e (blkMod δ (D.mem u).A.T (D.mem u').A.T p (D.R.rS + 1) 1 (zetaOf w) +
        (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Ep)) ≠ 0 := fun h => by
      have := hu.map (p1 sg.e); rw [h] at this; exact not_isUnit_zero this
    have hu2 : p2 sg.e (blkMod δ (D.mem u).A.T (D.mem u').A.T p (D.R.rS + 1) 1 (zetaOf w) +
        (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Ep)) ≠ 0 := fun h => by
      have := hu.map (p2 sg.e); rw [h] at this; exact not_isUnit_zero this
    rw [map_add (p1 sg.e), map_natCast (p1 sg.e) ((hex.choose : Fin 3) : ℕ)] at hu1
    rw [map_add (p2 sg.e), map_natCast (p2 sg.e) ((hex.choose : Fin 3) : ℕ)] at hu2
    simp only [b1] at hu1
    simp only [b2] at hu2
    have hqq : (sg.q : (D.s.atP p).Fp) * (sg.q : (D.s.atP p).Fp)⁻¹ = 1 := mul_inv_cancel₀ hq
    have h1' : ((p1 sg.e).comp (D.s.atP p).ιE) Z.det = p1 sg.e ((D.s.atP p).ιE (zetaOf w)) * ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det := by
      have := congrArg ((p1 sg.e).comp (D.s.atP p).ιE) hζZ
      rw [map_mul] at this
      exact this
    have h2' : ((p2 sg.e).comp (D.s.atP p).ιE) Z.det = p2 sg.e ((D.s.atP p).ιE (zetaOf w)) * ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det := by
      have := congrArg ((p2 sg.e).comp (D.s.atP p).ιE) hζZ
      rw [map_mul] at this
      exact this
    rw [hcs]
    refine key _ ?_ ?_
    · rw [v1, map_natCast (p1 sg.e) ((hex.choose : Fin 3) : ℕ)]
      refine mul_ne_zero hqi (mul_ne_zero hP2 ?_)
      have e : ((p1 sg.e).comp (D.s.atP p).ιE) Z.det + ((((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) +
          (sg.q : (D.s.atP p).Fp) * (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Fp)) *
            ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det =
          (sg.q : (D.s.atP p).Fp) * ((p1 sg.e ((D.s.atP p).ιE (zetaOf w)) + (((D.mem u).A.T : ℕ) : (D.s.atP p).Fp)) *
            (sg.q : (D.s.atP p).Fp)⁻¹ + (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Fp)) *
            ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det := by
        linear_combination h1' - ((p1 sg.e ((D.s.atP p).ιE (zetaOf w)) + (((D.mem u).A.T : ℕ) : (D.s.atP p).Fp)) *
          ((p1 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det) * hqq
      rw [e]
      exact mul_ne_zero (mul_ne_zero hq hu1) ((map_ne_zero ((p1 sg.e).comp (D.s.atP p).ιE)).2 hDr)
    · rw [v2, map_natCast (p2 sg.e) ((hex.choose : Fin 3) : ℕ)]
      refine mul_ne_zero hqi' (mul_ne_zero hP2 ?_)
      have e : ((p2 sg.e).comp (D.s.atP p).ιE) Z.det + ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) -
          (sg.q : (D.s.atP p).Fp) * (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Fp)) *
            ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det =
          -(sg.q : (D.s.atP p).Fp) * (-(p2 sg.e ((D.s.atP p).ιE (zetaOf w)) + (((D.mem u').A.T : ℕ) : (D.s.atP p).Fp)) *
            (sg.q : (D.s.atP p).Fp)⁻¹ + (((hex.choose : Fin 3) : ℕ) : (D.s.atP p).Fp)) *
            ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det := by
        linear_combination h2' - ((p2 sg.e ((D.s.atP p).ιE (zetaOf w)) + (((D.mem u').A.T : ℕ) : (D.s.atP p).Fp)) *
          ((p2 sg.e).comp (D.s.atP p).ιE) (Z.submatrix Fin.castSucc Fin.castSucc).det) * hqq
      rw [e]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hq) hu2) ((map_ne_zero ((p2 sg.e).comp (D.s.atP p).ιE)).2 hDr)
end Formalism.L2.SG.Pf.ThSomePf

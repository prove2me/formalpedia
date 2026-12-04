-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.fL_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:33.247039+00:00
-- url     : https://prove2.me/submissions/4bd49190-ddf5-464b-93aa-b11048b76f78

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_94.hex_e6.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_nIso_out
import Theorems.hex_5b.hex_5e.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_nIsoO_some
import Theorems.hex_7c.hex_0b.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_shM_mem
import Theorems.hex_49.hex_90.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mem_orbR_iff
import Theorems.hex_d9.hex_47.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_zAt_eq
import Theorems.hex_40.hex_b6.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_intLow_one
import Theorems.hex_30.hex_82.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_intUp_one
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_eb.hex_bf.Thm_Formalism_FourierDecayAlt_P_A5x6_pt_det_isUnit
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_fb.hex_5b.Thm_Formalism_L2_SG_Pf_LocModel_uLow_det
import Theorems.hex_8f.hex_e2.Thm_Formalism_L2_SG_Pf_LocModel_uUp_det
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_d3.hex_e7.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_bbIntegrand_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (hS : ModShift δ T T' p w)
    (hO : ∀ (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (c : (M p).Cls D.R.rS), OrbCut (M p) a c)
    (τ : Option ((M p).Cls D.R.rS)) :
    HasSum (fL M δ T T' p w τ) (BBtop M δ T T' p w τ) ∧ Summable (fun O => ‖fL M δ T T' p w τ O‖) := by
  cases ha : modPt δ T T' p w with
  | none =>
    have h0 : fL M δ T T' p w τ = fun _ => 0 := by
      funext O
      unfold fL
      rw [if_neg]
      rintro ⟨Y, -, ⟨w₀, hw₀, -⟩, -⟩
      rw [ha] at hw₀
      cases hw₀
    have hB : BBtop M δ T T' p w τ = 0 := by simp only [BBtop, ha]
    rw [h0, hB]
    exact ⟨hasSum_zero, by simpa using (summable_zero : Summable (fun _ : Set (MatP D p) => (0 : ℝ)))⟩
  | some a =>
    cases τ with
    | none =>
      have h0 : fL M δ T T' p w none = fun _ => 0 := by
        funext O
        unfold fL
        split_ifs <;> simp [nIsoO]
      have hB : BBtop M δ T T' p w none = 0 := by simp only [BBtop, ha]
      rw [h0, hB]
      exact ⟨hasSum_zero, by simpa using (summable_zero : Summable (fun _ : Set (MatP D p) => (0 : ℝ)))⟩
    | some c =>
      have hmat := hS a ha
      let V : Set (MatP D p) → ℂ := fun O => fL M δ T T' p w (some c) ((shE δ T T' p w).symm O)
      have hfV : fL M δ T T' p w (some c) = V ∘ shE δ T T' p w := by
        funext O
        simp only [V, Function.comp_apply, Equiv.symm_apply_apply]
      have hB : BBtop M δ T T' p w (some c) = dfac M δ T T' p w * (M p).BB a c := by simp only [BBtop, ha]
      have key := hO a c (dfac M δ T T' p w) V ?h0 ?h1
      · rw [hfV, hB]
        refine ⟨(Equiv.hasSum_iff (shE δ T T' p w)).2 key.1, ?_⟩
        exact (Equiv.summable_iff (shE δ T T' p w) (f := fun O => ‖V O‖)).2 key.2
      case h0 =>
        intro O hO'
        show fL M δ T T' p w (some c) {Y | Y + shM δ T T' p w ∈ O} = 0
        unfold fL
        rw [if_neg]
        rintro ⟨Y, hY, ⟨w₀, hw₀, xy, hxy⟩, hOY⟩
        rw [ha] at hw₀
        cases hw₀
        apply hO'
        refine ⟨xy, fun i j => ?_, ?_⟩
        · rw [zAt_eq hmat, ← hxy]
          exact add_mem (hY i j) (shM_mem M δ T T' p w i j)
        · have h1 : ∀ Z, Z ∈ O ↔ Z - shM δ T T' p w ∈ kkOrb M p Y := fun Z => by
            rw [← hOY]; simp
          ext Z
          rw [h1, zAt_eq hmat, ← hxy, mem_orbR_iff]
      case h1 =>
        rintro O ⟨xy0, hint0, rfl⟩
        have hL : IsLCls M δ T T' p w {Y | Y + shM δ T T' p w ∈ orbR (M p) (zAt a xy0)} := by
          refine ⟨zAt a xy0 - shM δ T T' p w, fun i j => sub_mem (hint0 i j) (shM_mem M δ T T' p w i j),
            ⟨a, ha, xy0, by rw [zAt_eq hmat, add_sub_cancel_right]⟩, ?_⟩
          ext Y
          have h := mem_orbR_iff M δ T T' p w (zAt a xy0 - shM δ T T' p w) (Y + shM δ T T' p w)
          rw [sub_add_cancel, add_sub_cancel_right] at h
          exact h
        set rep := hL.choose with hrepdef
        have hspec : IntP M p rep ∧ InOrbP δ T T' p w rep ∧
            {Y | Y + shM δ T T' p w ∈ orbR (M p) (zAt a xy0)} = kkOrb M p rep := hL.choose_spec
        obtain ⟨hrepI, ⟨w₀, hw₀, xy1, hrep⟩, hrepO⟩ := hspec
        rw [ha] at hw₀
        cases hw₀
        have hX : ∃ xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN a → (D.s.atP p).Ep),
            rep = Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp a xy.2 := ⟨xy1, hrep⟩
        have hZ : rep + shM δ T T' p w = Loc.uLow hX.choose.1 * a.mat * Loc.uUp a hX.choose.2 := by
          have h := zAt_eq hmat hX.choose
          unfold zAt at h
          rw [h, ← hX.choose_spec]
        refine ⟨hX.choose, ?_, ?_⟩
        · have hmem : rep ∈ kkOrb M p rep := ⟨1, 1, intLow_one M p, intUp_one M p, by simp⟩
          rw [← hrepO] at hmem
          rw [zAt_eq hmat hX.choose, ← hX.choose_spec]
          exact hmem
        · show fL M δ T T' p w (some c) {Y | Y + shM δ T T' p w ∈ orbR (M p) (zAt a xy0)} = _
          have hr : repL M δ T T' p w {Y | Y + shM δ T T' p w ∈ orbR (M p) (zAt a xy0)} = rep := by
            unfold repL; exact dif_pos hL
          have hph : phL M δ T T' p w rep = dfac M δ T T' p w *
              (M p).psiR (Loc.simpleLow (Loc.uLow hX.choose.1) + Loc.simpleUp (Loc.uUp a hX.choose.2)) := by
            unfold phL; simp only [ha]; rw [dif_pos hX]
          have hset : {xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN a → (D.s.atP p).Ep) |
              Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp a xy.2 ∈ kkOrb M p rep} =
              {xy | zAt a xy ∈ orbR (M p) (zAt a xy0)} := by
            ext xy
            simp only [← hrepO, zAt_eq hmat xy, Set.mem_ofPred_eq]
          have hwt : wtL M δ T T' p w rep = wtZ (M p) a (orbR (M p) (zAt a xy0)) := by
            unfold wtL wtZ muA; simp only [ha]; rw [hset]
          have hZi : ∀ i j, (Loc.uLow hX.choose.1 * a.mat * Loc.uUp a hX.choose.2) i j ∈ (M p).R := by
            intro i j; rw [← hZ]; exact add_mem (hrepI i j) (shM_mem M δ T T' p w i j)
          have hZd : IsUnit (Loc.uLow hX.choose.1 * a.mat * Loc.uUp a hX.choose.2).det := by
            rw [Matrix.det_mul, Matrix.det_mul, Formalism.L2.SG.Pf.LocModel.uLow_det, Formalism.L2.SG.Pf.LocModel.uUp_det,
              one_mul, mul_one, Formalism.MainNotions.LocalModelPeriodLattices.det_eq]
            exact Formalism.FourierDecayAlt.P.A5x6.pt_det_isUnit _
          have hth : thL M δ T T' p w rep = clsOf (M p) (Loc.uLow hX.choose.1 * a.mat * Loc.uUp a hX.choose.2) := by
            show clsOf (M p) (rep + shM δ T T' p w) = _
            rw [hZ]
          have hbb : (M p).bbIntegrand a c hX.choose =
              ((M p).nIso (Formalism.MainNotions.LocalOrbitGerms.Cls.toMat (M p) _ hZi hZd) (Quotient.out c) : ℂ) *
                (M p).psiR (Loc.simpleLow (Loc.uLow hX.choose.1) + Loc.simpleUp (Loc.uUp a hX.choose.2)) := by
            rw [Formalism.MainNotions.LocalOrbitGerms.Cls.bbIntegrand_eq, Formalism.MainNotions.LocalOrbitGerms.Cls.GG, dif_pos ⟨hZi, hZd⟩]
          have hcl : clsOf (M p) (Loc.uLow hX.choose.1 * a.mat * Loc.uUp a hX.choose.2) =
              some (Quotient.mk _ (Formalism.MainNotions.LocalOrbitGerms.Cls.toMat (M p) _ hZi hZd) : (M p).Cls D.R.rS) := by
            unfold clsOf; rw [dif_pos ⟨hZi, hZd⟩]; rfl
          unfold fL
          rw [if_pos hL, hr, hph, hwt, hth, hcl, hbb, nIso_out]
          erw [nIsoO_some]
          split_ifs with h1 h2 h2
          · ring
          · exact absurd (Option.some.inj h1) h2
          · exact absurd (congrArg some h2) h1
          · simp
end Formalism.L2.SG.Pf.LocOrbSumPf

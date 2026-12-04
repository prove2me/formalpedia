-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iotaBridgeRAC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:57.300593+00:00
-- url     : https://prove2.me/submissions/42e90798-8025-4d05-b346-75b427703773

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
import Theorems.hex_2b.hex_a2.Thm_Formalism_L2_SG_Pf_BridgeRA_bezoutMo
import Theorems.hex_89.hex_c4.Thm_Formalism_L2_SG_Pf_BridgeRA_cF_mem
import Theorems.hex_c1.hex_e9.Thm_Formalism_L2_SG_Pf_BridgeRA_dense_hat
import Theorems.hex_2a.hex_6f.Thm_Formalism_L2_SG_Pf_BridgeRA_hat_NgX
import Theorems.hex_14.hex_80.Thm_Formalism_L2_SG_Pf_BridgeRA_orth_of_eX
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_18.hex_14.Thm_Formalism_L2_SG_NormCut_Z_hA_mL
import Theorems.hex_6e.hex_29.Thm_Formalism_L2_SG_NormCut_fixes_inv
import Theorems.hex_d7.hex_e1.Thm_Formalism_L2_SG_NormCut_fixes_mul
import Theorems.hex_c6.hex_18.Thm_Formalism_L2_SG_NormCut_mem_mL_of_Kset
import Theorems.hex_66.hex_96.Thm_Formalism_L2_SG_Pf_BridgeRat_Mo_le_Lf
import Theorems.hex_8e.hex_ed.Thm_Formalism_L2_SG_Pf_BridgeRat_hA_hat
import Theorems.hex_4a.hex_a0.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_ratLink
import Theorems.hex_bb.hex_cf.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_smul
import Theorems.hex_2e.hex_dc.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_sub
import Theorems.hex_1c.hex_9d.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_sum
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_ac.hex_82.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sub
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_ea.hex_d1.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_sub_right
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_1d.hex_42.Thm_Formalism_L2_SG_Pf_unitaryCongruence_smul_mem_mL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.BridgeRat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BridgeRA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution : IotaBridgeRAC := by
  intro D X Y u Λ hΛ β b hb hK hN hRT j
  set A : X.B.I.Gf := ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) * X.xu u with hAdef
  set δ : X.B.I.Gf := A⁻¹ * b.2 * A with hδ
  have hbl : (Y.cs u).lamOf ((Y.cs u).base Λ) = Λ := (Y.cs u).base_lam Λ hΛ
  have hlat : ∀ y, y ∈ Λ ↔ hat X A y ∈ X.B.I.Lf := fun y => by
    have := (Y.cs u).lat_eq ((Y.cs u).base Λ) y
    rw [hbl] at this
    exact this
  have hfixE : ∀ a, hat X A (X.eX a) = incl X.B.I (X.crd (X.eX a)) := fun a => by
    unfold hat
    exact fixes_inv X (fixes_mul X (((Y.cs u).h ((Y.cs u).base Λ)).2 _ (Or.inl (Or.inl ⟨a, rfl⟩)))
      ((X.xu_fix u a).1))
  have hfixF : ∀ a, hat X A (X.fY a) = incl X.B.I (X.crd (X.fY a)) := fun a => by
    unfold hat
    exact fixes_inv X (fixes_mul X (((Y.cs u).h ((Y.cs u).base Λ)).2 _ (Or.inl (Or.inr ⟨a, rfl⟩)))
      ((X.xu_fix u a).2))
  have hTF : ∀ a, (X.Fu u).e a = X.eX a := (Formalism.L2.SG.Full.Full.frameTie (X := X) u u).1
  have hbwL : X.bw j ∈ X.B.I.Lf := (X.vectorsInLattice.2.2 j).1
  obtain ⟨y, hyΛ, ℓ, hℓ, hw⟩ := dense_hat X A hlat hbwL
  have hyL : hat X A y ∈ X.B.I.Lf := (hlat y).1 hyΛ
  set s : Fin D.R.rS → D.host.E := fun a => (VS D).hT (X.eX a) y with hs
  set t : Fin D.R.rS → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F :=
    fun a => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.ιE.symm (s a)) with ht

  have hsmall : ∀ a, ∃ c : ℕ, Nat.Coprime c X.B.g ∧ ZMod' X.B.I X.B.g ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t a) := by
    intro a
    obtain ⟨c, hc, hcm⟩ := (X.basisApprox a).1
    refine ⟨c, hc, ?_⟩
    have ht' : t a = hA X.B.I (incl X.B.I (X.crd (X.eX a))) (hat X A y) := by
      rw [← hfixE a, hA_hat]
    have e : (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t a =
        (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * hA X.B.I (X.e0 a) (X.bw j) -
          (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * hA X.B.I (X.e0 a) ℓ) -
          hA X.B.I ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.e0 a - incl X.B.I (X.crd (X.eX a)))) (hat X A y) := by
      rw [ht', hA_smul_left, map_natCast, hA_sub_left]
      have hy' : hat X A y = X.bw j - (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ℓ := by rw [hw]; abel
      rw [hy']
      simp only [hA_sub_right, hA_smul_right]
      ring
    rw [e]
    refine Z_sub X.B.I X.B.g (Z_sub X.B.I X.B.g (Z_smul X.B.I X.B.g (natCast_mem _ c) ((X.weightVectorsIntegral j).2.2 a).1)
      ⟨_, mul_mem (natCast_mem _ c) (hA_int X.B.I (X.vectorsInLattice.1 a).1 hℓ), rfl⟩) ?_
    exact Z_hA_mL X hcm hyL
  choose c hc hcZ using hsmall
  choose c' hc' hcF using fun a => cF_mem X a
  set N : ℕ := ∏ a, (c a * c' a) with hNdef
  have hNc : Nat.Coprime N X.B.g := Nat.Coprime.prod_left fun a _ => Nat.Coprime.mul_left (hc a) (hc' a)

  set x : (VS D).V := (N : D.host.E) • y - ∑ a, ((N : D.host.E) * s a) • X.fY a with hx
  have hcorr : ∀ a, ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t a) • incl X.B.I (X.crd (X.fY a)) ∈ mL X.B.I X.B.g := by
    intro a
    obtain ⟨τ, hτ, hτe⟩ := hcZ a
    have e : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) =
        ((∏ b ∈ Finset.univ.erase a, (c b * c' b) : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) *
          ((c a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (c' a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) := by
      rw [hNdef, ← Nat.cast_mul, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    have e2 : ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t a) • incl X.B.I (X.crd (X.fY a)) =
        (⟨_, mul_mem (natCast_mem _ (∏ b ∈ Finset.univ.erase a, (c b * c' b))) hτ⟩ : IntAf X.B.I.F X.B.I.E) •
          ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((c' a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (X.crd (X.fY a)))) := by
      rw [Subring.smul_def, smul_smul, smul_smul, e]
      congr 1
      linear_combination ((∏ b ∈ Finset.univ.erase a, (c b * c' b) : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) *
        (c' a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * hτe
    rw [e2]
    exact Submodule.smul_mem _ _ (smul_mem_mL X.B.I (hcF a))
  have hhatx : hat X A x = (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y -
      ∑ a, ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t a) • incl X.B.I (X.crd (X.fY a)) := by
    rw [hx, hat_sub, hat_smul, hat_sum]
    simp only [hat_smul, hfixF, map_mul, map_natCast, ht]
  have hmx : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y - hat X A x ∈ mL X.B.I X.B.g := by
    rw [hhatx, sub_sub_cancel]
    exact sum_mem fun a _ => hcorr a
  have hxΛ : x ∈ Λ := by
    rw [hlat]
    have hmL : mL X.B.I X.B.g ≤ X.B.I.Lf := (Mo_le_Lf X).trans' (mL_Mo X.B.I)
    have : hat X A x = (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y -
        ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y - hat X A x) := by abel
    rw [this]
    refine sub_mem ?_ (hmL hmx)
    have : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y = (⟨_, natCast_mem _ N⟩ : IntAf X.B.I.F X.B.I.E) • hat X A y := rfl
    rw [this]; exact Submodule.smul_mem _ _ hyL
  have hxo : ∀ a, (VS D).hT (X.eX a) x = 0 := by
    intro a
    rw [hx, map_sub, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, X.ef, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hs]
    ring
  have hxL : x ∈ Lrep Λ (lf D (X.Fu u)) := ⟨hxΛ, orth_of_eX X hxo⟩
  have hβx := hat_NgX X A hlat hfixE hfixF hTF (hRT x hxL)
  rw [hat_sub, hat_ratLink X A hb] at hβx

  have hδbw : (X.B.I.fmat δ - 1) *ᵥ X.bw j ∈ X.B.I.Lf := K_sub_mv X.B.I hK hbwL
  refine bezoutMo X hδbw hNc ?_
  have e3 : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((X.B.I.fmat δ - 1) *ᵥ X.bw j) =
      (X.B.I.fmat δ *ᵥ hat X A x - hat X A x) +
        (X.B.I.fmat δ - 1) *ᵥ (((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y - hat X A x) +
          (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ℓ)) := by
    rw [hw, ← Matrix.mulVec_smul, smul_add]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  rw [e3]
  refine add_mem hβx (mL_Mo X.B.I ?_)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hm2 : ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • hat X A y - hat X A x) +
      (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ℓ) ∈ mL X.B.I X.B.g := by
    refine add_mem hmx ?_
    have : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ℓ) =
        (⟨_, natCast_mem _ N⟩ : IntAf X.B.I.F X.B.I.E) • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ℓ) := rfl
    rw [this]; exact Submodule.smul_mem _ _ (smul_mem_mL X.B.I hℓ)
  exact sub_mem (mem_mL_of_Kset X hK _ hm2) hm2
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.krOf_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:09.264606+00:00
-- url     : https://prove2.me/submissions/10b78e4a-4e72-472b-bf25-016b9c9de380

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_2c.hex_7c.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_join
import Theorems.hex_8f.hex_cd.Thm_Formalism_L2_SG_Pf_LMK_blockProduct_append
import Theorems.hex_50.hex_4a.Thm_Formalism_L2_SG_Pf_LMK_blockProduct_shift
import Theorems.hex_51.hex_af.Thm_Formalism_L2_SG_Pf_LMK_gd_notBad
import Theorems.hex_62.hex_f2.Thm_Formalism_L2_SG_Pf_LMK_R_eq_O
import Theorems.hex_9c.hex_70.Thm_Formalism_L2_SG_Pf_LMK_hF_good
import Theorems.hex_8e.hex_b1.Thm_Formalism_L2_SG_Pf_LMK_unitIn_mul
import Theorems.hex_b4.hex_cc.Thm_Formalism_L2_SG_Pf_LMK_gd_elt
import Theorems.hex_34.hex_f2.Thm_Formalism_L2_SG_Pf_LMK_uS_mul
import Theorems.hex_bc.hex_f0.Thm_Formalism_L2_SG_Pf_LMK_pf_uS
import Theorems.hex_0a.hex_fb.Thm_Formalism_L2_SG_Pf_LMK_dph_none
import Theorems.hex_da.hex_b9.Thm_Formalism_L2_SG_Pf_LMK_pullS_N
import Theorems.hex_94.hex_3e.Thm_Formalism_L2_SG_Pf_LMK_kglob_join
import Theorems.hex_13.hex_8c.Thm_Formalism_L2_SG_Pf_LMK_scal_join
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_e9.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_modK_unitR
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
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
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_13.hex_d9.Thm_Formalism_L2_SG_DataCut_locK_eq_one
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_ce.hex_5e.Thm_Formalism_MainNotions_LocalOrbitGerms_KKAll_proved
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution (hMN : ModNorm D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' : ℕ) {m s : ℕ}
    (hs : 1 ≤ s) (hm : m + s ≤ D.R.rS + 1) (hnt : ¬ (m + s = D.R.rS + 1 ∧ s = 1))
    {h h' : TB.Pt D.host.E} (hl : TB.level h = m) (hl' : TB.level h' = m) {w w' : Point D.host.E m}
    (hw : ptOfList m h = some w) (hw' : ptOfList m h' = some w') {t t' : D.host.E} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (P : Finset (PlF D)) {X : Finset D.host.E} (hX : scal w ⊆ X) (hX' : scal w' ⊆ X)
    (htX : sgn D (m + s) * t ∈ X) (htX' : sgn D (m + s) * t' ∈ X) (hP : ∀ p, p ∉ P → Gd δ M p X) :
    KrOf δ M T T' (m + s) (TB.join h s t) (TB.join h' s t') =
      (((phi m h * blkN D 1 h ^ s : ℝ) : ℂ))⁻¹ * (((phi m h' * blkN D 1 h' ^ s : ℝ) : ℂ))⁻¹ *
        ∏ p ∈ P, (pullS M δ T T' (m + s) s p).N t t' h h' := by
  obtain ⟨W, hWo, hW⟩ := ptOfList_join hl hw hs ht
  obtain ⟨W', hWo', hW'⟩ := ptOfList_join hl' hw' hs ht'
  have hK : KrOf δ M T T' (m + s) (TB.join h s t) (TB.join h' s t') =
      Kglob δ M T T' (m + s) W W' /
        ((phi (m + s) (TB.join h s t) : ℂ) * (phi (m + s) (TB.join h' s t') : ℂ)) := by
    unfold KrOf
    rw [if_neg (by omega), if_neg (by omega), hWo, hWo']
  have hphi : ∀ (g : TB.Pt D.host.E) (x : D.host.E), TB.level g = m →
      phi (m + s) (TB.join g s x) = phi m g * blkN D 1 g ^ s *
        nrm (D := D) (nu D.R.rS (m + 1) (m + s)) x ^ (s * (s - 1) / 2) := by
    intro g x hg
    unfold phi TB.join
    rw [blockProduct_append, blockProduct_shift m s 1 g (by omega), hg]
    simp only [blockWeightPhi]
    have e1 : 1 + m = m + 1 := by ring
    have e2 : m + 1 + s - 1 = m + s := by omega
    have e3 : m + s - (m + s) = 0 := by omega
    rw [e1, e2, e3]
    ring
  have hWX : scal W ⊆ X := by rw [scal_join hW]; exact Finset.union_subset hX (by simpa using htX)
  have hWX' : scal W' ⊆ X := by rw [scal_join hW']; exact Finset.union_subset hX' (by simpa using htX')

  have hC : ∀ x ∈ X, x ≠ 0 → ∀ p, p ∉ P →
      A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE ((sgn D (m + s))⁻¹ * x)) = 1 := by
    intro x hx hx0 p hp
    have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) (hA p).1
    have hG := hP p hp
    have e : uS δ p (m + s) s * (D.s.atP p).ιE ((sgn D (m + s))⁻¹ * x) =
        (D.s.atP p).ιE x * PI.SupportDatumW.hF D δ p (m + s - s + 1) s := by
      rw [uS_mul, ← mul_assoc, mul_inv_cancel₀ (sgn_ne _), one_mul]
    rw [e]
    obtain ⟨h1, v, h2, h3⟩ := unitIn_mul (gd_elt hG hx hx0) (hF_good hA hG _ _)
    rw [R_eq_O (hA p) hG.1] at *
    exact Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.modK_unitR h1 h2 h3
  have hinv : ∀ x : D.host.E, (sgn D (m + s))⁻¹ * (sgn D (m + s) * x) = x := fun x => by
    rw [← mul_assoc, inv_mul_cancel₀ (sgn_ne _), one_mul]
  have hCt : ∀ p, p ∉ P → A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t) = 1 := fun p hp => by
    simpa [hinv] using hC _ htX (mul_ne_zero (sgn_ne _) ht) p hp
  have hCt' : ∀ p, p ∉ P → A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t') = 1 := fun p hp => by
    simpa [hinv] using hC _ htX' (mul_ne_zero (sgn_ne _) ht') p hp
  have hGp : ∀ p, p ∉ P → dph M δ T T' (m + s) s p t * (starRingEnd ℂ) (dph M δ T T' (m + s) s p t') *
      locK M δ T T' p (m + s) W W' = 1 := by
    intro p hp
    have hG := hP p hp
    rw [dph_none (hA p) hG.1, dph_none (hA p) hG.1,
      Formalism.L2.SG.DataCut.locK_eq_one Formalism.MainNotions.LocalOrbitGerms.KKAll_proved hA (gd_notBad hA T T' hG W hWX)
        (gd_notBad hA T T' hG W' hWX')]
    simp
  have pf1 := pf_uS hMN hA (m + s) s ht
  have pf2 := pf_uS hMN hA (m + s) s ht'
  have e4 : m + s - s + 1 = m + 1 := by omega
  have e5 : m + 1 + s - 1 = m + s := by omega
  rw [e4, e5] at pf1 pf2
  have f1 : ∏ p ∈ P, A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t) =
      (nrm (D := D) (nu D.R.rS (m + 1) (m + s)) t)⁻¹ := by
    rw [← pf1.2, finprod_eq_prod_of_mulSupport_subset]
    intro p hp; by_contra hpP; exact hp (hCt p hpP)
  have f2 : ∏ p ∈ P, A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t') =
      (nrm (D := D) (nu D.R.rS (m + 1) (m + s)) t')⁻¹ := by
    rw [← pf2.2, finprod_eq_prod_of_mulSupport_subset]
    intro p hp; by_contra hpP; exact hp (hCt' p hpP)
  have f3 : ∏ p ∈ P, dph M δ T T' (m + s) s p t * (starRingEnd ℂ) (dph M δ T T' (m + s) s p t') *
      locK M δ T T' p (m + s) W W' = Kglob δ M T T' (m + s) W W' := by
    rw [kglob_join T T' hs hnt t t' hW hW', finprod_eq_prod_of_mulSupport_subset]
    intro p hp; by_contra hpP; exact hp (hGp p hpP)
  rw [Finset.prod_congr rfl (fun p _ => pullS_N hA T T' p hs hm hnt hw hw' ht ht' hW hW'),
    Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_mul_distrib]
  have f1c : ∏ p ∈ P, ((A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t) : ℝ) : ℂ) =
      (((nrm (D := D) (nu D.R.rS (m + 1) (m + s)) t)⁻¹ : ℝ) : ℂ) := by rw [← f1]; push_cast; rfl
  have f2c : ∏ p ∈ P, ((A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t') : ℝ) : ℂ) =
      (((nrm (D := D) (nu D.R.rS (m + 1) (m + s)) t')⁻¹ : ℝ) : ℂ) := by rw [← f2]; push_cast; rfl
  rw [f1c, f2c, f3, hK, hphi h t hl, hphi h' t' hl']
  push_cast
  ring
end Formalism.L2.SG.Pf.LMK

-- Prove2me | Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:19:28.694605+00:00
-- url     : https://prove2.me/theorems/cc9fe19d-1116-5805-a8d4-a442a5e3a4a8
-- title:
--   Loc Model KS
-- statement:
--   Definitions and structural lemmas for Loc Model KS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean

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
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_SG_Pf_LocModel_good_cofinite
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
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
import Theorems.hex_40.hex_7a.Thm_P2M_PI_ProdFormulaE_Base_isUnit__E_fad958e51c22
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_a7.hex_ea.Thm_PI_SupportDatumW_twist_one_pow
import Theorems.hex_09.hex_cc.Thm_PI_SupportDatumW_twist_sq
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul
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
namespace Formalism.L2.SG.Pf.LMK
section Lists
variable {D : Formalism.BasicNotions.D7}
def sgn (D : Formalism.BasicNotions.D7) (i : ℕ) : D.host.E := (-1) ^ (D.R.rS + 1 - i)
theorem sgn_ne (i : ℕ) : sgn D i ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
def blkN (D : Formalism.BasicNotions.D7) : ℕ → TB.Pt D.host.E → ℝ
  | _, [] => 1
  | b, (s, t) :: rest => nrm (D := D) (nu D.R.rS b (b + s - 1)) t ^ s * blkN D (b + s) rest
end Lists
section Local
variable {D : Formalism.BasicNotions.D7}
theorem isUnit_rinv {B : Type} [CommRing B] {x : B} (hx : IsUnit x) : IsUnit (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact Units.isUnit _
theorem isUnit_twist (p : PlF D) (s : ℕ) : IsUnit (twist p s (1 : (D.s.atP p).Ep)) := by
  rw [PI.SupportDatumW.twist_one_pow]
  refine IsUnit.pow _ (IsUnit.of_mul_eq_one (twist p 1 (1 : (D.s.atP p).Ep)) ?_)
  rw [← sq]
  exact PI.SupportDatumW.twist_sq p
theorem isUnit_qE (p : PlF D) : IsUnit (qE p) := by
  unfold qE
  split
  · rename_i sg _
    have hq : ((sg.q : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp) ≠ 0 := by
      intro h0
      exact sg.q_irr.ne_zero (Subtype.ext h0)
    exact (isUnit_iff_ne_zero.2 hq).map _
  · exact isUnit_one
theorem unitAt_ne (p : PlF D) : uP p ≠ 0 := by
  have h0 := (D.host.g_prime 0).ne_zero
  have h1 := (D.host.g_prime 1).ne_zero
  have hg : (Lat.gS D : ℚ) ≠ 0 := by exact_mod_cast (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D).ne'
  unfold uP gpart
  split_ifs <;> simp [hg, h0, h1]
theorem isUnit_ιE (p : PlF D) {x : D.host.E} (hx : x ≠ 0) : IsUnit ((D.s.atP p).ιE x) :=
  (isUnit_iff_ne_zero.2 hx).map _
theorem isUnit_hF {δ : ∀ p : PlF D, (D.s.atP p).Fp} (p : PlF D) (hδ : δ p ≠ 0) (a s : ℕ) :
    IsUnit (PI.SupportDatumW.hF D δ p a s) := by
  unfold PI.SupportDatumW.hF
  refine ((isUnit_rinv (IsUnit.pow _ ?_)).mul (isUnit_twist p s)).mul (isUnit_rinv (isUnit_qE p))
  exact ((isUnit_iff_ne_zero.2 hδ).map _).mul (isUnit_ιE p (by exact_mod_cast unitAt_ne p))
def uS (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (i s : ℕ) : (D.s.atP p).Ep :=
  (D.s.atP p).ιE (sgn D i) * PI.SupportDatumW.hF D δ p (i - s + 1) s
theorem isUnit_uS {δ : ∀ p : PlF D, (D.s.atP p).Fp} (p : PlF D) (hδ : δ p ≠ 0) (i s : ℕ) :
    IsUnit (uS δ p i s) :=
  (isUnit_ιE p (sgn_ne i)).mul (isUnit_hF p hδ _ _)
def uT (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (hδ : δ p ≠ 0) (i s : ℕ) (t : D.host.E) (ht : t ≠ 0) :
    (D.s.atP p).Epˣ :=
  (isUnit_uS p hδ i s).unit * Units.map ((D.s.atP p).ιE : D.host.E →* (D.s.atP p).Ep) (Units.mk0 t ht)
end Local
section Good
variable {D : Formalism.BasicNotions.D7}
def onesPt (D : Formalism.BasicNotions.D7) (m : ℕ) : Point D.host.E m :=
  ⟨List.replicate m (1, 1), fun b hb => by
    rw [List.mem_replicate] at hb
    rw [hb.2]
    exact ⟨one_ne_zero, le_refl 1⟩, by simp⟩
def hpt (D : Formalism.BasicNotions.D7) (m : ℕ) (h : TB.Pt D.host.E) : Point D.host.E m := (ptOfList m h).getD (onesPt D m)
def etaW (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) {n : ℕ} (w : Point D.host.E n) :
    A5.Point (D.s.atP p).Ep :=
  match modPt δ T T' p w with
  | some a => Formalism.MainNotions.LocalModelPeriodLattices.tr a
  | none => LocModel.ePt _
def scal {n : ℕ} (w : Point D.host.E n) : Finset D.host.E := (w.1.map Prod.fst).toFinset
def Gd (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (X : Finset D.host.E) : Prop :=
  (M p).split = none ∧ (δ p ∈ 𝒪[(D.s.atP p).Fp] ∧ (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]) ∧
    ((D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O ∧ (D.s.atP p).ιE ((uP p : D.host.E)⁻¹) ∈ (D.s.atP p).O) ∧
    ∀ t ∈ X, ∀ k : Fin 3, t + ((k : ℕ) : D.host.E) ≠ 0 →
      (D.s.atP p).ιE (t + ((k : ℕ) : D.host.E)) ∈ (D.s.atP p).O ∧
        (D.s.atP p).ιE ((t + ((k : ℕ) : D.host.E))⁻¹) ∈ (D.s.atP p).O
theorem gd_finite (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (X : Finset D.host.E) : {p | ¬ Gd δ M p X}.Finite := by
  have h := LocModel.good_cofinite δ M hA X
  rw [Filter.eventually_cofinite] at h
  exact h
end Good
section PF
variable {D : Formalism.BasicNotions.D7}
def ModNorm (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (ν s : ℕ) (t : D.host.E), t ≠ 0 →
      (Function.mulSupport fun p => A5.modK (M p).R (tMod δ p ν s t)).Finite ∧
      ∏ᶠ p, A5.modK (M p).R (tMod δ p ν s t) = (nrm (D := D) ν t)⁻¹
def blkNr (D : Formalism.BasicNotions.D7) : ℕ → List (D.host.E × ℕ) → ℝ
  | _, [] => 1
  | b, (t, s) :: rest => nrm (D := D) (nu D.R.rS b (b + s - 1)) t ^ s * blkNr D (b + s) rest
end PF
section Sys
variable {D : Formalism.BasicNotions.D7}
def uU (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (i s : ℕ) : (D.s.atP p).Epˣ :=
  if h : IsUnit (uS δ p i s) then h.unit else 1
def dph (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' i s : ℕ)
    (p : PlF D) (t : D.host.E) : ℂ :=
  if i = D.R.rS + 1 ∧ s = 2 then
    (match (D.s.atP p).split with
      | some _ => (M p).psiR (tau0 p T T' * Ring.inverse (blkMod δ T T' p D.R.rS 2 (sgn D i * t)))
      | none => 1)
  else 1
def etaH (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' m : ℕ) (p : PlF D) (h : TB.Pt D.host.E) : A5.Point (D.s.atP p).Ep :=
  etaW δ T T' p (hpt D m h)
def pullS (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' i s : ℕ) (p : PlF D) : J.LocSys D.host.E (TB.Pt D.host.E) :=
  J.phaseSys (dph M δ T T' i s p)
    (J.pullSys (M p).R (M p).psiR s (D.s.atP p).ιE (uU δ p i s) (etaH δ T T' (i - s) p) fun _ _ _ => 0)
end Sys
section Kern
variable {D : Formalism.BasicNotions.D7}
def wt (D : Formalism.BasicNotions.D7) (m s : ℕ) (h : TB.Pt D.host.E) : ℝ :=
  match ptOfList m h with
  | some _ => (phi m h * blkN D 1 h ^ s)⁻¹
  | none => 0
end Kern
section Pull
variable {D : Formalism.BasicNotions.D7}
def X1 (X0 : Finset D.host.E) (c t t' : D.host.E) : Finset D.host.E := X0 ∪ {c * t, c * t', t⁻¹ - t'⁻¹}
def Qf (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (X0 : Finset D.host.E) (c : D.host.E) (P : Finset (PlF D)) (t t' : D.host.E) :
    Finset (PlF D) :=
  (gd_finite δ M hA (X1 X0 c t t')).toFinset \ P
def outS (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' i s : ℕ) (P : Finset (PlF D)) (Q : D.host.E → D.host.E → Finset (PlF D)) :
    J.LocSys D.host.E (TB.Pt D.host.E) where
  N := fun t t' h h' => ∏ q ∈ Q t t', (pullS M δ T T' i s q).N t t' h h'
  Th := fun _ _ _ => 0
  B := fun _ _ => 1
  L := ⨅ p : {p // p ∉ P}, (pullS M δ T T' i s p.1).L
  L' := ⨅ p : {p // p ∉ P}, (pullS M δ T T' i s p.1).L'
def sysP (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' i s : ℕ) (P : Finset (PlF D)) (Q : D.host.E → D.host.E → Finset (PlF D)) :
    Option {p // p ∈ P} → J.LocSys D.host.E (TB.Pt D.host.E)
  | none => outS M δ T T' i s P Q
  | some p => pullS M δ T T' i s p.1
end Pull
section Lat
variable {D : Formalism.BasicNotions.D7}
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end Lat
section AssemblyPull
variable {D : Formalism.BasicNotions.D7} {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end AssemblyPull
section Top
variable {D : Formalism.BasicNotions.D7}
def thetaT {K : Type} [CommRing K] (R : Subring K) (ψ : AddChar K ℂ) (c : K) (h h' : A5.Point K) : ℂ :=
  if hu : IsUnit (c + ((nSh c : ℕ) : K)) then A5.Ns R ψ 1 h h' hu.unit hu.unit else 0
def topS (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) : J.LocSys D.host.E (TB.Pt D.host.E) :=
  J.topSys (M p).R (M p).psiR (D.s.atP p).ιE (uU δ p (D.R.rS + 1) 1) (tau0 p T T')
    (etaH δ T T' (D.R.rS + 1 - 1) p) (thetaT (M p).R (M p).psiR)
def outT (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (P : Finset (PlF D)) (Q : D.host.E → D.host.E → Finset (PlF D)) :
    J.LocSys D.host.E (TB.Pt D.host.E) where
  N := fun t t' h h' => ∏ q ∈ Q t t', (topS M δ T T' q).N t t' h h'
  Th := fun _ _ _ => 0
  B := fun _ _ => 1
  L := ⨅ p : {p // p ∉ P}, (topS M δ T T' p.1).L
  L' := ⊤
def sysT (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (P : Finset (PlF D)) (Q : D.host.E → D.host.E → Finset (PlF D)) :
    Option {p // p ∈ P} → J.LocSys D.host.E (TB.Pt D.host.E)
  | none => outT M δ T T' P Q
  | some p => topS M δ T T' p.1
end Top
section AssemblyTop
variable {D : Formalism.BasicNotions.D7} {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end AssemblyTop
end Formalism.L2.SG.Pf.LMK
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.LMK
end Formalism.L2.SG.Pf



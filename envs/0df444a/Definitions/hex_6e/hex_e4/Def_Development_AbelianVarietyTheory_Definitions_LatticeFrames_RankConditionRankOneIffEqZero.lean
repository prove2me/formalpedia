-- Prove2me | Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:58:01.618504+00:00
-- url     : https://prove2.me/theorems/6ee41ad8-1015-52d4-b4b9-ae8d8b733cb7
-- title:
--   Rank Condition Rank One Iff Eq Zero
-- statement:
--   Definitions and structural lemmas for Rank Condition Rank One Iff Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b6.hex_30.Thm_GlobalTheory_Core_Rk_Pts_RKAll_rkWin
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_Core_Rk_Pts_RKRoom_rkWeak
import Theorems.hex_ce.hex_37.Thm_GlobalTheory_Core_Rk_Pts_RKRoom_rkWin
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MemLoc_TAct_cong
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_Mem_nonempty_record_of_locStage
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_45.hex_98.Thm_P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8
import Theorems.hex_b0.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103
import Theorems.hex_c0.hex_a0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_atTN_du_5727f8040545
import Theorems.hex_80.hex_f7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38
import Theorems.hex_85.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_standardTuple_isLattice_dea7c7d11dfc
import Theorems.hex_4f.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__exampleLevel_near_lower_b95255b3b16e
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
import Theorems.hex_08.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__exampleWeight_cloud_gap_four_ef9baba5b84c
import Theorems.hex_c9.hex_df.Thm_P2M_Formalism_BasicNotions_Examples__exampleWeight_middle_entries_d1ab3549644c
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
def Pts.ofFam {ε : ℝ} (F : FamCore ε) : Pts where
  Ix := F.Ix
  D := F.D
  Ix_ne y := let ⟨x, h, _, _, hn⟩ := F.exists_pt y; ⟨x, h, hn⟩
  same x i i' := ⟨F.R_eq x i i', (F.TT_eq x i).trans (F.TT_eq x i').symm, F.realisedChain_torus_eq x i i', F.q_eq x i i', F.d_eq x i i',
    F.g_eq x i i', (F.pde_eq x i i').1, (F.pde_eq x i i').2, F.QS_eq x i i', fun p h h' => by
      have e := congrFun (F.art_eq x i i') p
      unfold artNum at e
      rw [dif_pos h, dif_pos h'] at e
      exact Prod.mk.inj e⟩
namespace FamInh
structure LvP where
  T : ℕ
  prime : T.Prime
  big : 991 < T
  π : 𝓞 H0.E
  mem : (π : H0.E) ∈ H0.K
  norm : (π : H0.E) * H0.conj (π : H0.E) = (T : H0.E)
  cong : (π - 1) ∈ Ideal.span {((H0.QS * H0.q * H0.d * (H0.g 0 * H0.g 1) ^ 2 : ℕ) : 𝓞 H0.E)}
instance (p : LvP) : Fact p.T.Prime := ⟨p.prime⟩
abbrev Ht (p : LvP) (t : R0.A) : Host R0 :=
  { H0 with
    TT := Finset.univ
    u0 := t
    levelPrimes := insert p.T H0.levelPrimes
    g_level := fun i => Finset.mem_insert_of_mem (H0.g_level i)
    pde_level := ⟨Finset.mem_insert_of_mem H0.pde_level.1, Finset.mem_insert_of_mem H0.pde_level.2⟩
    level_coprimeS := fun l hl => (Finset.mem_insert.1 hl).elim
      (fun e => by
        rw [e]
        exact Nat.Coprime.pow_right (2 + 2) ((Nat.coprime_primes p.prime Nat.prime_two).2 (by have := p.big; omega)))
      (H0.level_coprimeS l)
    ccK_coprime := fun q _ => by
      rw [show H0.ccK = ⊤ from rfl, Ideal.absNorm_top]; exact Nat.coprime_one_left q }
def hcA (c : ℕ) : HCParam R0 :=
  { hc0 with
    u := fun i => hc0.u i + if i.1 = 0 then (c : ℚ) else 0
    u_gt_v := fun i => by
      have := hc0.u_gt_v i
      have h2 : (0 : ℚ) ≤ if i.1 = 0 then (c : ℚ) else 0 := by split_ifs <;> positivity
      dsimp only
      linarith
    v_gt_u := fun i => by simpa using hc0.v_gt_u i
    u_last_gt := fun h h' => by
      have := hc0.u_last_gt h h'
      have h2 : (0 : ℚ) ≤ if R0.k - 1 = 0 then (c : ℚ) else 0 := by split_ifs <;> positivity
      dsimp only
      linarith
    u_half := fun i => by
      obtain ⟨z, hz⟩ := hc0.u_half i
      by_cases h : i.1 = 0
      · exact ⟨z + c, by simp only [h, if_true, hz]; push_cast; ring⟩
      · exact ⟨z, by simp only [h, if_false, hz, add_zero]⟩ }
abbrev pkg (N : ℕ) : ClsPkg where
  cls := fun _ => Fin (N + 1)
  clsFin := fun _ => inferInstance
  stab := fun _ _ => Unit
  stabGrp := fun _ _ => inferInstance
  stabFin := fun _ _ => inferInstance
  DGam := 1
  DGam_pos := one_pos
  dvd := fun _ _ => by simp
def perS (N : ℕ) (s : ℂ) : FK (Fin (N + 1)) →ₗ[ℂ] En 1 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun φ F => s * φ 0 () * F 0) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
theorem tH (p : LvP) (t : R0.A) : THyp (Ht p t) := ⟨exampleHost_typeHypothesis.cond, exampleHost_typeHypothesis.bb, exampleHost_typeHypothesis.jac⟩
def gap (p : LvP) (t : R0.A) : LocalGap (Ht p t) := LocalGap.localGapOfRecord GlobalTheory.Mem.nonempty_record_of_locStage.some _
def lbl (p : LvP) (t : R0.A) : Lbl (Ht p t) :=
  (lbl_nonempty (Ht p t) (tH p t) 5 (by norm_num) (by decide) (by decide)).some
theorem LvP.ne_two (p : LvP) : p.T ≠ 2 := by have := p.big; omega
theorem LvP.ne_pde (p : LvP) : p.T ≠ H0.pde ∧ p.T ≠ H0.pde' := by
  have := p.big
  exact ⟨show p.T ≠ 751 by omega, show p.T ≠ 991 by omega⟩
set_option maxHeartbeats 1600000 in

def recd (p : LvP) (t : R0.A) (c N : ℕ) (s : ℂ) : D7 :=
  letI := (Ht p t).cmStar
  hostLevelRecord (Ht p t) (W := Unit) () (fun _ _ => hcA c) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) 1 one_pos (fun _ _ l h => exampleWeight_cloud_gap_four l h) (fun _ _ => false) (fun _ _ _ => rfl)
    (fun _ _ l h => by
      have := exampleWeight_middle_entries l h
      simp only [Bool.false_eq_true, if_false, sub_zero]
      simp only [hcA, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_zero]
      exact this)
    (fun _ _ => 1) (fun _ _ => one_pos) (fun _ => 1) (fun _ => one_pos) 0 (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
    (fun _ => pkg N) (fun _ => p.T) (dstarOf p.T) (dstarOf_pos p.T) (fun _ => 1) (fun _ => one_pos) 2 one_lt_two
    (fun _ => exampleLevel_near_lower Tau0 p.T) exampleHost_type_primes_split (tH p t) (fun _ => Finset.mem_insert_self _ _) (fun _ => p.ne_pde) (fun _ => p.π)
    (fun _ => p.mem) (fun _ => p.norm) (fun _ => p.cong)
    (fun _ i _ => ((hostSpacesOfNorm (Ht p t) p.T (p.π : (Ht p t).E) p.norm).X i).L0)
    (fun _ i _ => ((hostSpacesOfNorm (Ht p t) p.T (p.π : (Ht p t).E) p.norm).X i).standardTuple_isLattice)
    (gap p t) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => false) (fun _ => rfl) 1 1 1 le_rfl Unit (fun _ => ()) (fun _ => ())
    (lbl p t) (fun _ => p.ne_two) (fun _ _ => perS N s) (fun _ => ⊤)
    (localDataAtServedPlace' (Ht p t) (fun _ _ => hcA c) (fun _ : Unit => pkg N) (fun _ => p.T) (fun _ _ => 0) (fun _ => 0) (fun _ _ => ∅))
    (localData_rank_eq_classes (Ht p t) (fun _ _ => hcA c) (fun _ : Unit => pkg N) (fun _ => p.T) (fun _ _ => 0) (fun _ => 0) (fun _ _ => ∅))
section Rank
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (N : ℕ)
theorem colTo_one (j : ℕ) : colTo (chainN hc (pkg N)) j (fun _ _ => 1) = fun _ _ => ((N : ℂ) + 1) ^ j := by
  induction j with
  | zero => funext _ _; simp [colTo]
  | succ j ih =>
    show (chainN hc (pkg N)).K j (colTo (chainN hc (pkg N)) j (fun _ _ => 1)) = _
    rw [ih]
    funext c y
    have e : ∀ a : Fin (N + 1), (chainN hc (pkg N)).wt j a • (chainN hc (pkg N)).Kmap j a c (fun _ => ((N : ℂ) + 1) ^ j) =
        fun _ => ((N : ℂ) + 1) ^ j := fun a => by
      rw [chainN_Kmap hc (pkg N) j a c]
      simp [ColumnChain.wt]
    have e2 : (chainN hc (pkg N)).K j (fun _ _ => ((N : ℂ) + 1) ^ j) c = ∑ _a : Fin (N + 1), fun _ : Unit => ((N : ℂ) + 1) ^ j := by
      unfold ColumnChain.K Formalism.ThetaLiftIndependence.kerOpM
      rw [Finset.sum_congr rfl fun a _ => e a]
    refine (congrFun e2 y).trans ?_
    simp [pow_succ]
    ring
variable (T : ℕ) [Fact T.Prime] (Dst : ℝ) (hD : 0 < Dst) (hT : T ≠ 2) (s : ℂ)
theorem rk_le_one : rkC (chainN hc (pkg N)) (atTN hc (pkg N) T Dst hD 1 one_pos 2 one_lt_two)
    (periodN hc (pkg N) (En 1) (perS N s)) ≤ 1 := by
  unfold rkC
  refine (Submodule.finrank_le _).trans ?_
  show finrank ℂ (Module.Dual ℂ (En 1)) ≤ 1
  rw [Subspace.dual_finrank_eq]
  simp
theorem rk_zero : rkC (chainN hc (pkg N)) (atTN hc (pkg N) T Dst hD 1 one_pos 2 one_lt_two)
    (periodN hc (pkg N) (En 1) (perS N 0)) = 0 := by
  unfold rkC
  have : PhiC (chainN hc (pkg N)) (atTN hc (pkg N) T Dst hD 1 one_pos 2 one_lt_two)
      (periodN hc (pkg N) (En 1) (perS N 0)) = 0 := by
    ext φ F
    show (0 : ℂ) * _ * _ = 0
    simp
  rw [this, LinearMap.range_zero, finrank_bot]
include hT in

theorem rk_one : rkC (chainN hc (pkg N)) (atTN hc (pkg N) T Dst hD 1 one_pos 2 one_lt_two)
    (periodN hc (pkg N) (En 1) (perS N 1)) = 1 := by
  refine le_antisymm (rk_le_one hc N T Dst hD 1) ?_
  unfold rkC
  haveI : FiniteDimensional ℂ (periodN hc (pkg N) (En 1) (perS N 1)).Mt := inferInstanceAs (FiniteDimensional ℂ (En 1))
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h ⟨fun _ _ => 1, by rw [atTN_Mram _ _ _ _ _ _ _ _ _ hT]; trivial⟩)
    (WithLp.toLp 2 fun _ => (1 : ℂ))
  have h2 : (1 : ℂ) * colTo (chainN hc (pkg N)) R.m (fun _ _ => 1) (0 : Fin (N + 1)) () * 1 = 0 := h1
  rw [colTo_one] at h2
  have h3 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  simp [h3] at h2
end Rank
variable (p : LvP)
theorem recd_dU (t c N s u) : dU (recd p t c N s) u = N + 1 :=
  (atTN_du (fun _ : Tau2 R0 => hcA c) (pkg N) p.T (dstarOf p.T) (dstarOf_pos p.T) 1 one_pos 2 one_lt_two p.ne_two).trans (by simp)
theorem columnRank_eq_one_of_rankOne (t c N u) : rkC ((recd p t c N 1).mem u).C ((recd p t c N 1).mem u).A ((recd p t c N 1).mem u).P = 1 :=
  rk_one (fun _ : Tau2 R0 => hcA c) N p.T (dstarOf p.T) (dstarOf_pos p.T) p.ne_two
theorem columnRank_eq_zero_of_rankZero (t c N u) : rkC ((recd p t c N 0).mem u).C ((recd p t c N 0).mem u).A ((recd p t c N 0).mem u).P = 0 :=
  rk_zero (fun _ : Tau2 R0 => hcA c) N p.T (dstarOf p.T) (dstarOf_pos p.T)
theorem rankCondition_rankOne_iff_eq_zero (t c N u) : RK (recd p t c N 1) u ↔ N = 0 := by
  show dU _ u < 2 * _ ↔ _
  rw [recd_dU, columnRank_eq_one_of_rankOne]; omega
theorem not_rankCondition_rankZero (t c N u) : ¬ RK (recd p t c N 0) u := by
  show ¬ dU _ u < 2 * _
  rw [recd_dU, columnRank_eq_zero_of_rankZero]; omega
theorem recd_sameHost (t c N s p' t' c' N' s') : SameHost (recd p t c N s) (recd p' t' c' N' s') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem recd_sameTops (t c N s p' t' c' N' s') : SameTops (recd p t c N s) (recd p' t' c' N' s') ↔ c = c' := by
  constructor
  · intro H
    have := (H ⟨R0.tau1 0, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩ ⟨R0.tau1 0, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩
      ⟨(0 : R0.A), Finset.mem_univ _⟩ ⟨(0 : R0.A), Finset.mem_univ _⟩
      (show 0 < R0.k by decide) (show 0 < R0.k by decide) rfl rfl rfl).1
    have h2 : hc0.u ⟨0, by decide⟩ + (c : ℚ) = hc0.u ⟨0, by decide⟩ + (c' : ℚ) := this
    exact_mod_cast add_left_cancel h2
  · rintro rfl τ τ' _ _ h h' _ _ _
    exact ⟨rfl, rfl⟩
theorem val_cast (u₀ : ℕ) (h : u₀ < R0.n) : (R0.ofNat u₀ : R0.A).val = u₀ := R0.toFrame.val_ofNat_of_lt h
theorem exists_const (a b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → a - C * x ^ ε ≤ b ∧ b ≤ C * (2 : ℕ) * x ^ ε := by
  refine ⟨|a| + |b|, fun x hx => ?_⟩
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε
  have h3 := le_abs_self a
  have h4 := le_abs_self b
  have h5 := neg_abs_le b
  have h6 := abs_nonneg a
  have h7 := abs_nonneg b
  have h8 : |a| + |b| ≤ (|a| + |b|) * x ^ ε := le_mul_of_one_le_right (by linarith) h2
  refine ⟨by linarith, ?_⟩
  push_cast
  nlinarith
def fam (N : ℝ → ℕ) (s : ℂ) : Pts :=
  ⟨fun _ => R0.A, fun x t => recd p t 0 (N x) s, Pts.ne_of_forall fun _ => ⟨0⟩, fun _ _ _ => recd_sameHost ..⟩
def xOf : ℝ := ((recd p 0 0 0 0).mem ()).A.Xu
theorem fam_someAt (N : ℝ → ℕ) (s : ℂ) {Q : ℝ → ∀ D : D7, D.what₂.Word → Prop} (x₀ : ℝ)
    (h : ∀ x, x₀ ≤ x → ∀ t, Q x (recd p t 0 (N x) s) ()) : (fam p N s).SomeAt Q :=
  ⟨x₀, fun x hx _ u₀ hu => ⟨R0.ofNat u₀, val_cast u₀ hu, (recd_sameTops ..).2 rfl, (), h x hx _⟩⟩
theorem fam_yes {ε : ℝ} (hε : 0 < ε) : (fam p (fun _ => 0) 1).RKAll ∧ (fam p (fun _ => 0) 1).RKWin ∧
    (fam p (fun _ => 0) 1).RKRoom ε ∧ (fam p (fun _ => 0) 1).RKWeak ε := by
  have h : (fam p (fun _ => 0) 1).RKRoom ε := by
    obtain ⟨C, h⟩ := exists_const (Real.log (xOf p)) (Real.log p.T) hε.le
    exact ⟨C, C, fam_someAt p _ _ 1 fun x hx t => ⟨h x hx, (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩
  exact ⟨⟨0, fun _ _ _ => ⟨(), (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩, h.rkWin, h, h.rkWeak hε⟩
theorem fam_zero (N : ℝ → ℕ) (ε : ℝ) :
    ¬ (fam p N 0).RKAll ∧ ¬ (fam p N 0).RKWin ∧ ¬ (fam p N 0).RKRoom ε ∧ ¬ (fam p N 0).RKWeak ε := by
  have hw : ¬ (fam p N 0).RKWin := fun h => by
    obtain ⟨x₀, h⟩ := Pts.SomeAt.exists h
    obtain ⟨i, u, hu⟩ := h x₀ le_rfl ⟨(0 : R0.A)⟩
    exact not_rankCondition_rankZero _ _ _ _ _ hu
  refine ⟨?_, hw, fun h => hw h.rkWin, ?_⟩
  · rintro ⟨x₀, h⟩
    obtain ⟨u, hu⟩ := h x₀ le_rfl (0 : R0.A)
    exact not_rankCondition_rankZero _ _ _ _ _ hu
  · rintro ⟨CT, h⟩
    obtain ⟨x₀, h⟩ := h.exists
    obtain ⟨i, u, -, hu, -⟩ := h x₀ le_rfl ⟨(0 : R0.A)⟩
    exact absurd (columnRank_eq_zero_of_rankZero p i 0 _ u) hu.ne'
def cls (c : ℕ) (s : ℂ) : ℝ → D7 → Prop := fun _ D => ∃ t, D = recd p t c 0 s
example : HypEx (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 1 ∨ F = fam p (fun _ => 0) 0) (fun _ F => F)
      (fun ε F => F.RKRoom ε) ∧
    ¬ HypAll (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 1 ∨ F = fam p (fun _ => 0) 0) (fun _ F => F)
      (fun ε F => F.RKRoom ε) := by
  refine ⟨fun δ hδ => ?_, fun h => (fam_zero p _ _).2.2.1 (h (1 / 100) (by norm_num) (by norm_num) _ (Or.inr rfl))⟩
  have h0 : 0 < min (δ / 2) (1 / 100) := by positivity
  exact ⟨_, h0, (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by norm_num), _, Or.inl rfl,
    (fam_yes p h0).2.2.1⟩
end FamInh
end GlobalTheory.Core.Rk
end



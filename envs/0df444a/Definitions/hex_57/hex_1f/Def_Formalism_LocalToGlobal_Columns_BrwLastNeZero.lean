-- Prove2me | Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- name    : Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:37:42.870158+00:00
-- url     : https://prove2.me/theorems/571fef49-6020-5050-a649-33d56725b98f
-- title:
--   Brw Last Ne Zero
-- statement:
--   Definitions and structural lemmas for Brw Last Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb
import Theorems.hex_4f.hex_e2.Thm_Formalism_L2_Col_kap_succ_k
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
section Sums
variable {κ : ℕ}
end Sums
section Shape
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
def kIdx (i : Fin (kap R + 1)) : Fin R.k := Fin.cast (kap_succ_k R) i
def kFirst (R : Ranks) : Fin R.k := ⟨0, by have := R.m_add_three_le_k; omega⟩
def kLast (R : Ranks) : Fin R.k := ⟨R.k - 1, by have := R.m_add_three_le_k; omega⟩
structure HCShape (u : Pr.Word) (a b' S : ℝ) : Prop where

  cloud : ∀ (τ : X.Tau) (i : Fin R.k), 0 < i.1 → i.1 < R.k - 1 →
    0 ≤ (((W.hc u τ).u i : ℚ) : ℝ) ∧ (((W.hc u τ).u i : ℚ) : ℝ) ≤ S

  top : ∀ τ ∈ W.tops, a ≤ (W.aTop u τ : ℝ) ∧ (W.aTop u τ : ℝ) ≤ 2 * a ∧ b' ≤ (W.bTop u τ : ℝ) ∧ (W.bTop u τ : ℝ) ≤ 2 * b'

  oth_last : ∀ τ, τ ∉ W.tops → -(1 / 2 : ℝ) ≤ (((W.hc u τ).u (kLast R) : ℚ) : ℝ)
  oth_first : ∀ τ, τ ∉ W.tops → (((W.hc u τ).u (kFirst R) : ℚ) : ℝ) ≤ 3 * S

  k_le : 4 * (R.k : ℝ) ≤ S
  kS_le : (R.k : ℝ) * S ≤ b'
structure HCCloud (u : Pr.Word) (S : ℝ) : Prop where
  v_cloud : ∀ τ, τ ∉ W.tops → ∀ i : Fin (R.k - 1), 0 ≤ (((W.hc u τ).v i : ℚ) : ℝ) ∧ (((W.hc u τ).v i : ℚ) : ℝ) ≤ S
  first : ∀ τ, τ ∉ W.tops → (((W.hc u τ).u (kFirst R) : ℚ) : ℝ) -
    (((W.hc u τ).v ⟨0, by have := R.m_add_three_le_k; omega⟩ : ℚ) : ℝ) ≤ 2 * S
  last : ∀ τ, τ ∉ W.tops → (((W.hc u τ).u (kLast R) : ℚ) : ℝ) =
    (((W.hc u τ).v ⟨R.k - 2, by have := R.m_add_three_le_k; omega⟩ : ℚ) : ℝ) - 1 / 2
variable {W}
section Proofs
variable {u : Pr.Word} {a b' S : ℝ}
end Proofs
end Shape
section Inst
open Formalism.BasicNotions.Examples₂
def shapeU : Fin 8 → ℚ := ![1207/2, 47/2, 39/2, 31/2, 23/2, 15/2, 7/2, -519/2]
def shapeB : Fin 2 → ℚ := ![300, 320]
def shapeE : Fin 2 → ℚ := ![310, 330]
def shapeTop : HCParam R0 where
  u := shapeU
  v := hcV
  b := shapeB
  e := shapeE
  u_gt_v := by
    intro i
    fin_cases i <;> simp [shapeU, hcV] <;> norm_num
  v_gt_u := by
    intro i
    fin_cases i <;> simp [shapeU, hcV] <;> norm_num
  u_last_gt := by
    intro h h'
    simp [shapeU, shapeB, R0]
    norm_num
  gap_be := by
    intro j
    fin_cases j <;> simp [shapeB, shapeE, R0] <;> norm_num
  gap_eb := by
    intro j h
    fin_cases j
    · simp [shapeB, shapeE, R0]; norm_num
    · simp [R0] at h
  e_int := by
    intro j
    fin_cases j
    · exact ⟨310, by simp [shapeE]⟩
    · exact ⟨330, by simp [shapeE]⟩
  u_half := by
    intro i
    fin_cases i
    · exact ⟨603, by simp [shapeU]; norm_num⟩
    · exact ⟨23, by simp [shapeU]; norm_num⟩
    · exact ⟨19, by simp [shapeU]; norm_num⟩
    · exact ⟨15, by simp [shapeU]; norm_num⟩
    · exact ⟨11, by simp [shapeU]; norm_num⟩
    · exact ⟨7, by simp [shapeU]; norm_num⟩
    · exact ⟨3, by simp [shapeU]; norm_num⟩
    · exact ⟨-260, by simp [shapeU]; norm_num⟩
  v_int := hc0.v_int
  b_int := by
    intro j
    fin_cases j
    · exact ⟨300, by simp [shapeB]⟩
    · exact ⟨320, by simp [shapeB]⟩
variable (X : Fields) (Word : Type) (tops : Finset X.Tau)
def shapeHC (τ : X.Tau) : HCParam R0 := if τ ∈ tops then shapeTop else hc0
def shapeWts : Wts X Word R0 where
  row := fun τ => RowPar.of (shapeHC X tops τ)
  hc := fun _ τ => shapeHC X tops τ
  tops := tops
end Inst
section Inst2
open Formalism.BasicNotions.Examples₂
variable (X : Fields) (Pr : Primes X) (tops : Finset X.Tau)
end Inst2
end Formalism.L2.Col



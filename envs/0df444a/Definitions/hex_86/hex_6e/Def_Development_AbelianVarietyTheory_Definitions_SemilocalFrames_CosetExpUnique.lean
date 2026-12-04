-- Prove2me | Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:18:05.433062+00:00
-- url     : https://prove2.me/theorems/866e1174-d4dd-566c-80ad-6edd95b5be7a
-- title:
--   Coset Exp Unique
-- statement:
--   Definitions and structural lemmas for Coset Exp Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_ce.hex_3d.Thm_GlobalTheory_Hk_RealChar_a_le
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ef.hex_74.Thm_P2M_Formalism_BasicNotions_Examples___0_cong_b4206119e400
import Theorems.hex_d4.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples___0_mem_K_e38fe37fc731
import Theorems.hex_49.hex_08.Thm_P2M_Formalism_BasicNotions_Examples___0_norm_d343fc88a443
import Theorems.hex_99.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__examplePrime_mem_levelPrimes_d398079d9b60
import Theorems.hex_e9.hex_36.Thm_P2M_Formalism_BasicNotions_Examples__examplePrime_prime_980fabbe9c67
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
namespace GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
def hcMk (R : Ranks) (Del h : ℕ) (U W : ℚ) (B : ℤ) (hDel : 1 ≤ Del) (hh : R.t + 3 ≤ 2 * h)
    (hU : 4 * (Del : ℚ) * ((R.k : ℚ) - 2) < U) (hW : W < 0) (hB : -(B : ℚ) < W)
    (hUi : ∃ z : ℤ, U = z + 1 / 2) (hWi : ∃ z : ℤ, W = z + 1 / 2) : HCParam R where
  u := fun i => if i.1 = 0 then U else if i.1 + 1 = R.k then W else 4 * (Del : ℚ) * ((R.k : ℚ) - 1 - (i.1 : ℚ)) - 1 / 2
  v := fun i => 4 * (Del : ℚ) * ((R.k : ℚ) - 2 - (i.1 : ℚ))
  b := fun j => (B : ℚ) + 2 * (h : ℚ) * (j.1 : ℚ)
  e := fun j => (B : ℚ) + 2 * (h : ℚ) * (j.1 : ℚ) + h
  u_gt_v := fun i => by
    have hi := i.2
    have hD : (1 : ℚ) ≤ Del := by exact_mod_cast hDel
    by_cases h0 : i.1 = 0
    · simp only [h0, if_true]; simpa using hU
    · have h1 : i.1 + 1 ≠ R.k := by omega
      simp only [h0, h1, if_false]; linarith
  v_gt_u := fun i => by
    have hi := i.2
    by_cases h1 : i.1 + 1 + 1 = R.k
    · have : (R.k : ℚ) = (i.1 : ℚ) + 2 := by exact_mod_cast h1.symm
      simp only [h1, if_true, Nat.succ_ne_zero, if_false]; rw [this]; linarith
    · simp only [h1, Nat.succ_ne_zero, if_false]; push_cast; linarith
  u_last_gt := fun h h' => by
    have := R.m_add_three_le_k
    have h0 : R.k - 1 ≠ 0 := by omega
    have h1 : R.k - 1 + 1 = R.k := by omega
    simp only [h0, h1, if_true, if_false]; simpa using hB
  gap_be := fun j => by
    have : (R.t : ℚ) + 3 ≤ 2 * h := by exact_mod_cast hh
    linarith
  gap_eb := fun j hj => by
    have : (R.t : ℚ) + 3 ≤ 2 * h := by exact_mod_cast hh
    push_cast; linarith
  e_int := fun j => ⟨B + 2 * h * j.1 + h, by push_cast; ring⟩
  u_half := fun i => by
    by_cases h0 : i.1 = 0
    · simpa only [h0, if_true] using hUi
    · by_cases h1 : i.1 + 1 = R.k
      · simpa only [h0, h1, if_true, if_false] using hWi
      · simp only [h0, h1, if_false]
        exact ⟨4 * Del * (R.k - 1 - i.1) - 1, by push_cast; ring⟩
  v_int := fun i => ⟨4 * Del * (R.k - 2 - i.1), by push_cast; ring⟩
  b_int := fun j => ⟨B + 2 * h * j.1, by push_cast; ring⟩
structure Num (R : Ranks) (x eps : ℝ) (Del h : ℕ) : Prop where
  Del_pos : 1 ≤ Del
  hh : R.t + 3 ≤ 2 * h
  x_ge : 1 ≤ x
  third : x ^ (eps / 3) ≤ x ^ eps / 2
  a_le : 4 * x ^ ((11 : ℝ) / 2) ≤ bx x eps
  kx : 2 * (R.k : ℝ) * x ≤ Real.exp (x ^ eps / 2)
  eta_le : 2 * (R.m : ℝ) * h ≤ Real.exp (x ^ eps / 2)
  kDel : 4 * (R.k : ℝ) * Del ≤ Real.exp (x ^ eps / 2)
  eta_log : Real.log (2 * (R.m : ℝ) * h) ≤ x ^ (eps / 4)
theorem Num.facts {R : Ranks} {x eps : ℝ} {Del h : ℕ} (N : Num R x eps Del h) :
    Real.exp (x ^ eps / 2) ≤ bpC x eps ∧ bpC x eps ≤ aC x eps ∧ Real.exp (x ^ eps / 2) ≤ bx x eps ∧
      bx x eps ≤ aC x eps ∧ 4 * aC x eps ≤ bx x eps ^ 2 ∧ 2 * (R.k : ℝ) ≤ bpC x eps / x ∧ bpC x eps / x ≤ bpC x eps ∧
      (5 : ℝ) ≤ R.k ∧ 2 * (R.k : ℝ) ≤ Real.exp (x ^ eps / 2) := by
  have hx := N.x_ge
  have hL : 0 ≤ x ^ eps := by positivity
  have hb : 0 < bx x eps := Real.exp_pos _
  have hY : 1 ≤ x ^ ((11 : ℝ) / 2) := Real.one_le_rpow hx (by norm_num)
  have hX : 1 ≤ Real.exp (x ^ (eps / 3)) := Real.one_le_exp (by positivity)
  have hba : bx x eps ≤ aC x eps := by unfold aC; nlinarith
  have h1 : Real.exp (x ^ eps / 2) ≤ bpC x eps := by
    unfold bpC
    rw [le_div_iff₀ (by positivity), ← Real.exp_add]
    refine le_trans ?_ hba
    exact Real.exp_le_exp.2 (by linarith [N.third])
  have hk : (5 : ℝ) ≤ R.k := by
    have := R.m_add_three_le_k; have := R.two_le_m
    exact_mod_cast (by omega : 5 ≤ R.k)
  have hbp : 0 ≤ bpC x eps := le_trans (Real.exp_pos _).le h1
  refine ⟨h1, ?_, Real.exp_le_exp.2 (by linarith), hba, ?_, ?_, div_le_self hbp hx, hk, ?_⟩
  · unfold bpC; exact div_le_self (by linarith) hX
  · unfold aC; nlinarith [N.a_le]
  · rw [le_div_iff₀ (by linarith)]; linarith [N.kx]
  · nlinarith [N.kx]
theorem half_k (R : Ranks) : ∃ z : ℤ, ((R.k : ℚ) - 1) / 2 = z + 1 / 2 := by
  obtain ⟨c, hc⟩ := R.k_even
  exact ⟨c - 1, by rw [hc]; push_cast; ring⟩
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
def hcTop (N : Num R x eps Del h) : HCParam R :=
  hcMk R Del h ((⌈aC x eps⌉ : ℚ) + ((R.k : ℚ) - 1) / 2) (-(⌈bpC x eps⌉ : ℚ) - ((R.k : ℚ) - 1) / 2)
    (⌈bpC x eps⌉ + ⌊bpC x eps / x⌋) N.Del_pos N.hh
    (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := N.facts
      have h1 := Int.le_ceil (aC x eps)
      have h2 := N.kDel
      have h3 : (0 : ℝ) ≤ Del := by positivity
      have : 4 * (Del : ℝ) * ((R.k : ℝ) - 2) < (⌈aC x eps⌉ : ℝ) + ((R.k : ℝ) - 1) / 2 := by nlinarith
      exact_mod_cast this)
    (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := N.facts
      have h1 := Int.le_ceil (bpC x eps)
      have : -(⌈bpC x eps⌉ : ℝ) - ((R.k : ℝ) - 1) / 2 < 0 := by linarith
      exact_mod_cast this)
    (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := N.facts
      have h1 := Int.lt_floor_add_one (bpC x eps / x)
      have : -((⌈bpC x eps⌉ + ⌊bpC x eps / x⌋ : ℤ) : ℝ) < -(⌈bpC x eps⌉ : ℝ) - ((R.k : ℝ) - 1) / 2 := by
        push_cast; linarith
      exact_mod_cast this)
    (by obtain ⟨z, hz⟩ := half_k R; exact ⟨⌈aC x eps⌉ + z, by rw [hz]; push_cast; ring⟩)
    (by obtain ⟨z, hz⟩ := half_k R; exact ⟨-⌈bpC x eps⌉ - z - 1, by rw [hz]; push_cast; ring⟩)
def hcOff (N : Num R x eps Del h) : HCParam R :=
  hcMk R Del h (4 * (Del : ℚ) * ((R.k : ℚ) - 2) + 4 * R.k * Del + 1 / 2) (-1 / 2) ⌈bx x eps⌉ N.Del_pos N.hh
    (by have : (0 : ℚ) ≤ 4 * R.k * Del := by positivity
        linarith)
    (by norm_num)
    (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := N.facts
      have h1 := Int.le_ceil (bx x eps)
      have : -((⌈bx x eps⌉ : ℤ) : ℝ) < -1 / 2 := by linarith
      exact_mod_cast this)
    ⟨4 * Del * (R.k - 2) + 4 * R.k * Del, by push_cast; ring⟩ ⟨-1, by norm_num⟩
structure Arith (H : Host R) where
  T : ℕ
  T_prime : T.Prime
  hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E
  ht : THyp H
  hlev : T ∈ H.levelPrimes
  hpde : T ≠ H.pde ∧ T ≠ H.pde'
  pz : 𝓞 H.E
  hK : (pz : H.E) ∈ H.K
  hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E)
  hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)}
open Classical in

def hcAll (H : Host R) (N : Num R x eps Del h) (τ : Tau2 R) : HCParam R :=
  if ∃ t : H.TT, (τ : R.GG) = R.tau1 t then hcTop N else hcOff N
def rcd (H : Host R) (A : Arith H) (G : LocalGap H) (N : Num R x eps Del h) (Gam : ℝ) (hG : 1 < Gam) : D7 :=
  haveI : Fact A.T.Prime := ⟨A.T_prime⟩
  rankRecord H (hcAll H N) Del (by exact_mod_cast N.Del_pos)
    (fun τ l hl => by unfold hcAll; split_ifs <;> simp [hcTop, hcOff, hcMk] <;> ring)
    (fun τ l hl => by
      have h1 : l + 1 + 1 ≠ R.k := by omega
      unfold hcAll; split_ifs <;> simp [hcTop, hcOff, hcMk, h1] <;> (left; ring))
    (fun _ _ => 1) (fun _ _ => one_pos) (fun _ => 1) (fun _ => one_pos) 1 A.T A.T
    (by exact_mod_cast A.T_prime.pos) Gam hG le_rfl
    (by have : (0 : ℝ) ≤ 1 / ((R.f : ℝ) * R.k) * A.T := by positivity
        linarith)
    A.hg A.ht A.hlev A.hpde A.pz A.hK A.hpz A.hcong G
@[irreducible] def P (n : ℕ) : ℝ := 2 ^ n
def H1 : Host R0 :=
  { H0 with
    TT := {0}
    splitBound := 6
    split_small := fun p hp h2 hle => by
      have := hp.two_le
      interval_cases p
      · exact absurd rfl h2
      · show jacobiSym (-599) 3 = 1; norm_num
      · exact absurd hp (by norm_num)
      · show jacobiSym (-599) 5 = 1; norm_num
      · exact absurd hp (by norm_num)
    small_le := fun l hl h2 hd =>
      absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
        (hl.dvd_of_dvd_pow (show l ∣ 2 ^ (2 + 2) from hd))) h2 }
def A1 : Arith H1 :=
  ⟨T0, examplePrime_prime, exampleHost_type_primes_split, ⟨exampleHost_typeHypothesis.cond, exampleHost_typeHypothesis.bb, exampleHost_typeHypothesis.jac⟩, examplePrime_mem_levelPrimes, examplePrime_ne_split_primes, π0O, π0_mem_K, π0_norm, π0_cong⟩
def Rk (α e κ : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ e + 1) (h3 : e + 1 ≤ κ) (h4 : α + 2 ≤ κ) : Ranks :=
  have a1 : 2 ^ 1 ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) h1
  have a2 : 2 ^ α ≤ 2 * 2 ^ e := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h2
  have a3 : 2 * 2 ^ e ≤ 2 ^ κ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h3
  have a4 : 2 ^ α * 4 ≤ 2 ^ κ := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h4
    rwa [pow_add] at this
  { toFrame := Formalism.HC.cyclicFrame e, k := 2 ^ κ, m := 2 ^ α, t := 4 * 2 ^ κ + 1
    k_even := (Nat.even_pow.2 ⟨even_two, by omega⟩)
    m_even := (Nat.even_pow.2 ⟨even_two, by omega⟩)
    t_odd := ⟨2 * 2 ^ κ, by ring⟩
    two_le_m := by omega
    m_add_three_le_k := by omega
    rank_add_five_le := by omega
    three_m_lt_t := by omega
    m_le_f := a2
    f_le_k := a3
    m_sq_le_N := by nlinarith }
end GlobalTheory.Diag.PG.Model
end
noncomputable section
namespace GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab
end GlobalTheory.Diag.PG.DatumModel
end



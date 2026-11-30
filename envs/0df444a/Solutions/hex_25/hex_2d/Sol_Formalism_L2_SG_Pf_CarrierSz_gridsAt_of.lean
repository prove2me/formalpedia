-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.gridsAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:28:29.172016+00:00
-- url     : https://prove2.me/submissions/6e0cb3be-6e33-45e1-970e-3afe1c4ef1df

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Theorems.hex_57.hex_20.Thm_Formalism_L2_SG_Pf_CarrierSz_pickIn_spec
import Theorems.hex_63.hex_da.Thm_Formalism_L2_SG_Pf_CarrierSz_first_level_node_spec
import Theorems.hex_38.hex_8c.Thm_Formalism_L2_SG_Pf_CarrierSz_first_level_nodes_separated
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (c : Cfg) (l N : ℕ) (hN : 2 ≤ N) (hlen : 6 * (N : ℝ) ^ 3 + 6 * N ≤ c.Del / 2 - 5 / 2) :
    GridsAt c l N (gridOf c l N) (grid1Of c l N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set α : ℝ := 5 / 2 - c.v l with hα
  set β : ℝ := c.Del / 2 - c.v l with hβ
  have hlenab : β - α = c.Del / 2 - 5 / 2 := by rw [hα, hβ]; ring
  set q : ℝ := (β - α) / (6 * N) with hq
  have hq6 : β - α = 6 * N * q := by rw [hq]; field_simp
  have hq1 : (N : ℝ) ^ 2 + 1 ≤ q := by
    rw [hq, le_div_iff₀ (by positivity)]
    nlinarith
  have hq2 : (1 : ℝ) < q := by nlinarith
  have hgL : ∀ a : ℕ, C.gridL α β N a = α + 2 * N * q + (2 * (a : ℝ) - 2) * q := by
    intro a
    unfold C.gridL
    rw [← hq, hq6]
    field_simp
    ring

  have hgrid : ∀ a, ∀ y ∈ gridOf c l N a, 1 ≤ a ∧ a ≤ N ∧ C.gridL α β N a ≤ y ∧
      y ≤ C.gridL α β N a + q - 1 := by
    intro a y hy
    unfold gridOf at hy
    split_ifs at hy with ha
    · rw [Finset.mem_singleton] at hy
      subst hy
      have := pickIn_spec c (A := C.gridL α β N a) (B := C.gridL α β N a + q - 1) (by linarith [hq2])
      exact ⟨ha.1, ha.2, this.1, this.2.1⟩
    · simp at hy
  have hgridP : ∀ a, ∀ y ∈ gridOf c l N a, c.P y ≠ 0 ∧ c.P (y + 1) ≠ 0 := by
    intro a y hy
    unfold gridOf at hy
    split_ifs at hy with ha
    · rw [Finset.mem_singleton] at hy
      subst hy
      have := pickIn_spec c (A := C.gridL α β N a) (B := C.gridL α β N a + q - 1) (by linarith [hq2])
      exact ⟨this.2.2.1, this.2.2.2⟩
    · simp at hy

  have hgridB : ∀ a, ∀ y ∈ gridOf c l N a, α + 2 * N * q ≤ y ∧ y + 1 ≤ α + 4 * N * q := by
    intro a y hy
    obtain ⟨ha1, haN, hlo, hhi⟩ := hgrid a y hy
    rw [hgL] at hlo hhi
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
    have hq0 : 0 ≤ q := by nlinarith
    constructor <;> nlinarith

  have hg1 : ∀ y ∈ grid1Of c l N, α ≤ y ∧ y + 1 ≤ α + (N : ℝ) ^ 3 - 5 / 2 ∧ c.P y ≠ 0 ∧ c.P (y + 1) ≠ 0 := by
    intro y hy
    unfold grid1Of at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hs := first_level_node_spec c l N j
    have hjN : (j : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.mp hj
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ j := by positivity
    refine ⟨by nlinarith [hs.1], ?_, hs.2.2.1, hs.2.2.2⟩
    have : (j : ℝ) * (N : ℝ) ^ 2 ≤ ((N : ℝ) - 1) * (N : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [hs.2.1]
  have hlen' : 6 * (N : ℝ) ^ 3 + 6 * N ≤ 6 * N * q := by rw [← hq6, hlenab]; exact hlen
  have hq3 : (N : ℝ) ^ 2 + 1 ≤ q := hq1
  have hqpos : 0 < q := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlenab]; exact hlen
  · intro a y hy
    exact hgrid a y hy
  · intro y hy
    obtain ⟨h1, h2, -, -⟩ := hg1 y hy
    simp only [Cfg.cutIntervalLong, Set.mem_ofPred_eq]
    rw [hα] at h1 h2
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro y hy y' hy' hne e he e' he'
    unfold grid1Of at hy hy'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hy'
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have he1 : e = 0 ∨ e = 1 := by simpa using he
    have he1' : e' = 0 ∨ e' = 1 := by simpa using he'
    have hN8 : (N : ℝ) ^ 2 / 8 + 1 ≤ (N : ℝ) ^ 2 - 1 / 2 := by nlinarith
    rcases Nat.lt_or_gt_of_ne hjj with h | h
    · have := first_level_nodes_separated c l N h
      rw [abs_sub_comm]
      rcases he1 with rfl | rfl <;> rcases he1' with rfl | rfl <;>
        · rw [abs_of_nonneg (by linarith)]; linarith
    · have := first_level_nodes_separated c l N h
      rcases he1 with rfl | rfl <;> rcases he1' with rfl | rfl <;>
        · rw [abs_of_nonneg (by linarith)]; linarith
  · intro y hy a y' hy' e he e' he'
    obtain ⟨h1, h2, -, -⟩ := hg1 y hy
    obtain ⟨h3, -⟩ := hgridB a y' hy'
    have he1 : e = 0 ∨ e = 1 := by simpa using he
    have he1' : e' = 0 ∨ e' = 1 := by simpa using he'
    have hN3 : (N : ℝ) ^ 2 + 1 + 1 ≤ (N : ℝ) ^ 3 := by nlinarith
    have hgap : (N : ℝ) ^ 3 + 5 / 2 ≤ 2 * N * q - (N : ℝ) ^ 3 := by nlinarith
    rw [abs_sub_comm]
    rcases he1 with rfl | rfl <;> rcases he1' with rfl | rfl <;>
      · rw [abs_of_nonneg (by linarith)]; linarith
  · intro y hy
    have hβq : β = α + 6 * N * q := by linarith
    simp only [Cfg.cutI, Set.mem_ofPred_eq]
    rcases hy with ⟨a, ha⟩ | hy
    · obtain ⟨h1, h2⟩ := hgridB a y ha
      obtain ⟨hP1, hP2⟩ := hgridP a y ha
      rw [hα] at h1 h2
      rw [hβ] at hβq
      refine ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩, hP1, hP2⟩
    · obtain ⟨h1, h2, hP1, hP2⟩ := hg1 y hy
      have hN6 : (N : ℝ) ^ 3 ≤ 6 * N * q := by nlinarith
      rw [hα] at h1 h2
      rw [hβ] at hβq
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hP1, hP2⟩
end Formalism.L2.SG.Pf.CarrierSz

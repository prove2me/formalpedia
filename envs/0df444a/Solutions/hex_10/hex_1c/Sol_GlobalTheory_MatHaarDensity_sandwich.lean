-- Prove2me | solution 1 for GlobalTheory.MatHaarDensity.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:15:27.905395+00:00
-- url     : https://prove2.me/submissions/46282216-7262-49ee-8642-bbdb2315afe8

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Theorems.hex_91.hex_3c.Thm_GlobalTheory_MatHaarDensity_defect_euclid
import Theorems.hex_96.hex_a2.Thm_GlobalTheory_MatHaarDensity_continuous_expL
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_MatHaarDensity_expL_zero
import Theorems.hex_6d.hex_70.Thm_GlobalTheory_MatHaarDensity_isOpen_near_one
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich
variable {m : ℕ}
namespace GlobalTheory.MatHaarDensity
theorem _root_.solution (S : Set (Matrix (Fin m) (Fin m) ℂ)) (hS : PI.IsMatGroup S) (hmem : ∀ X, expL S X ∈ S)
    (hsurj : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ S, (∀ i j, ‖(g - 1) i j‖ < δ) →
      ∃ X : lieE S, ‖X‖ < ρ ∧ expL S X = g)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∃ η : ℝ, 0 < η ∧ ∀ X : lieE S, ‖X‖ < η → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ Y : lieE S, ‖Y - X‖ < (1 - ε) * r → ∃ Z : lieE S, ‖Z‖ < r ∧ expL S Y = expL S X * expL S Z) ∧
      (∀ Z : lieE S, ‖Z‖ < r → ∃ Y : lieE S, ‖Y - X‖ < (1 + ε) * r ∧ expL S Y = expL S X * expL S Z) := by
  obtain ⟨ρ, hρ, hd⟩ := defect_euclid m (ε / 8) (by positivity) (by linarith)
  obtain ⟨δ, hδ, hO⟩ := hsurj ρ hρ
  set O := {g : Matrix (Fin m) (Fin m) ℂ | ∀ i j, ‖(g - 1) i j‖ < δ} with hOdef
  have hOo : IsOpen O := isOpen_near_one δ
  have h1O : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ O := by intro i j; simpa using hδ
  have hc := continuous_expL S
  have n0 : Metric.ball (0 : lieE S) ρ ∩ expL S ⁻¹' O ∈ 𝓝 (0 : lieE S) :=
    inter_mem (Metric.ball_mem_nhds _ hρ) ((hOo.preimage hc).mem_nhds (by simpa [expL_zero] using h1O))
  obtain ⟨η, hη, k0⟩ := Metric.mem_nhds_iff.1 n0
  refine ⟨η, hη, fun X hX => ?_⟩
  obtain ⟨hXρ, hXO⟩ := k0 (mem_ball_zero_iff.2 hX)
  obtain ⟨hiS, hi1⟩ := hS.2.2.2 _ (hmem X)
  have hi2 : (expL S X)⁻¹ * expL S X = 1 := mul_eq_one_comm.1 hi1
  have n1 : Metric.ball (0 : lieE S) ρ ∩ (fun Y => (expL S X)⁻¹ * expL S Y) ⁻¹' O ∈ 𝓝 X := by
    refine inter_mem (Metric.isOpen_ball.mem_nhds hXρ) ?_
    refine (hOo.preimage (continuous_const.matrix_mul hc)).mem_nhds ?_
    simpa [hi2] using h1O
  have n2 : Metric.ball (0 : lieE S) ρ ∩ (fun Z => expL S X * expL S Z) ⁻¹' O ∈ 𝓝 (0 : lieE S) := by
    refine inter_mem (Metric.ball_mem_nhds _ hρ) ?_
    refine (hOo.preimage (continuous_const.matrix_mul hc)).mem_nhds ?_
    simpa [expL_zero] using hXO
  obtain ⟨s1, hs1, k1⟩ := Metric.mem_nhds_iff.1 n1
  obtain ⟨s2, hs2, k2⟩ := Metric.mem_nhds_iff.1 n2
  rw [mem_ball_zero_iff] at hXρ
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs1 hs2)] with r hr
  obtain ⟨hr0, hr⟩ := hr
  rw [lt_min_iff] at hr
  constructor
  · intro Y hY
    obtain ⟨hYb, hYO⟩ := k1 (mem_ball_iff_norm.2 (show ‖Y - X‖ < s1 by nlinarith [hr.1]))
    rw [mem_ball_zero_iff] at hYb
    obtain ⟨Z, hZ, hZe⟩ := hO _ (hS.2.2.1 _ hiS _ (hmem Y)) hYO
    have he : expL S Y = expL S X * expL S Z := by
      rw [hZe, ← Matrix.mul_assoc, hi1, Matrix.one_mul]
    refine ⟨Z, ?_, he⟩
    have b1 : ‖Y - X - Z‖ ≤ ε / 8 * ‖Y - X‖ + 3 * (ε / 8) * ‖Z‖ := hd X Y Z hXρ hYb hZ he
    have b2 := norm_sub_le (Y - X) (Y - X - Z)
    rw [sub_sub_cancel] at b2
    generalize ‖Y - X - Z‖ = a at *
    generalize ‖Y - X‖ = d at *
    generalize ‖Z‖ = z at *
    have c1 : (1 - 3 * (ε / 8)) * z ≤ (1 + ε / 8) * d := by linarith
    have c2 : (1 + ε / 8) * d < (1 + ε / 8) * ((1 - ε) * r) := by gcongr
    have c3 : (1 + ε / 8) * ((1 - ε) * r) ≤ (1 - 3 * (ε / 8)) * r := by
      rw [← mul_assoc]; gcongr; nlinarith
    exact lt_of_mul_lt_mul_left (c1.trans_lt (c2.trans_le c3)) (by linarith)
  · intro Z hZ
    obtain ⟨hZb, hZO⟩ := k2 (mem_ball_zero_iff.2 (hZ.trans hr.2))
    rw [mem_ball_zero_iff] at hZb
    obtain ⟨Y, hYb, he⟩ := hO _ (hS.2.2.1 _ (hmem X) _ (hmem Z)) hZO
    refine ⟨Y, ?_, he⟩
    have b1 : ‖Y - X - Z‖ ≤ ε / 8 * ‖Y - X‖ + 3 * (ε / 8) * ‖Z‖ := hd X Y Z hXρ hYb hZb he
    have b2 := norm_add_le (Y - X - Z) Z
    rw [sub_add_cancel] at b2
    generalize ‖Y - X - Z‖ = a at *
    generalize ‖Y - X‖ = d at *
    generalize ‖Z‖ = z at *
    have c1 : (1 - ε / 8) * d ≤ (1 + 3 * (ε / 8)) * z := by linarith
    have c2 : (1 + 3 * (ε / 8)) * z < (1 + 3 * (ε / 8)) * r := by gcongr
    have c3 : (1 + 3 * (ε / 8)) * r ≤ (1 - ε / 8) * ((1 + ε) * r) := by
      rw [← mul_assoc]; gcongr; nlinarith
    exact lt_of_mul_lt_mul_left (c1.trans_lt (c2.trans_le c3)) (by linarith)
end GlobalTheory.MatHaarDensity

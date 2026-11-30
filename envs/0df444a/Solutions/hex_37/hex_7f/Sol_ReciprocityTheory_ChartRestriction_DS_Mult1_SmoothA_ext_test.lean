-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.ext_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:07.816141+00:00
-- url     : https://prove2.me/submissions/dda4a6f7-debc-4128-800e-014ad6917820

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Theorems.hex_f0.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_closed
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
open scoped Manifold
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {φ : Mat k r → ℂ} (hφ : IsTestG φ) :
    ∃ Φ : Mat k r → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ HasCompactSupport Φ ∧
      ∀ g ∈ GV k r, Φ g = φ g := by
  classical
  obtain ⟨hCk, K, hK, hvan⟩ := hφ
  have hK' : IsCompact (K : Set (Mt k r)) := hK
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_ball (0 : Mt k r)
  have hc : ∀ y : Mt k r, Convex ℝ (if (y : Mat k r) ∈ GV k r then ({φ y} : Set ℂ)
      else if ‖y‖ < R + 1 then Set.univ else ({0} : Set ℂ)) := by
    intro y
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
    · exact convex_singleton _
  have hout : ∀ y : Mt k r, R < ‖y‖ → (y : Mat k r) ∈ GV k r → φ y = 0 := by
    intro y hy hyG
    refine hvan y hyG fun hyK => ?_
    have this : y ∈ Metric.ball (0 : Mt k r) R := hR hyK
    rw [Metric.mem_ball, dist_zero_right] at this
    linarith
  have key : ∀ x : Mt k r, ∃ U ∈ 𝓝 x, ∃ g : Mt k r → ℂ,
      ContMDiffOn 𝓘(ℝ, Mt k r) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) g U ∧
        ∀ y ∈ U, g y ∈ (if (y : Mat k r) ∈ GV k r then ({φ y} : Set ℂ)
          else if ‖y‖ < R + 1 then Set.univ else ({0} : Set ℂ)) := by
    intro x
    by_cases hxR : ‖x‖ < R + 1
    · have hB : Metric.ball (0 : Mt k r) (R + 1) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hxR)
      by_cases hx : (x : Mat k r) ∈ GV k r
      · obtain ⟨U, f', hU, hxU, hf', hfe⟩ := hCk x hx
        refine ⟨U ∩ Metric.ball 0 (R + 1), Filter.inter_mem (hU.mem_nhds hxU) hB, f',
          hf'.contMDiffOn.mono Set.inter_subset_left, fun y hy => ?_⟩
        have hyR : ‖y‖ < R + 1 := by
          have := hy.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this
        split_ifs with hyG
        · exact (hfe y hy.1 hyG).symm
        · exact Set.mem_univ _
      · refine ⟨(GV k r)ᶜ ∩ Metric.ball 0 (R + 1),
          Filter.inter_mem (gv_closed.isOpen_compl.mem_nhds hx) hB, fun _ => 0, contMDiffOn_const,
          fun y hy => ?_⟩
        have hyR : ‖y‖ < R + 1 := by
          have := hy.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this
        split_ifs with hyG hyR'
        · exact absurd hyG hy.1
        · exact Set.mem_univ _
    · have hC : (Metric.closedBall (0 : Mt k r) R)ᶜ ∈ 𝓝 x := by
        refine Metric.isClosed_closedBall.isOpen_compl.mem_nhds ?_
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
        linarith
      refine ⟨(Metric.closedBall (0 : Mt k r) R)ᶜ, hC, fun _ => 0, contMDiffOn_const,
        fun y hy => ?_⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      split_ifs with hyG hyR
      · exact (hout y hy hyG).symm
      · exact Set.mem_univ _
      · exact rfl
  first
  | obtain ⟨Φ, hΦ⟩ := exists_smooth_forall_mem_convex_of_local (I := 𝓘(ℝ, Mt k r)) hc key
  | obtain ⟨Φ, hΦ⟩ := exists_smooth_forall_mem_convex_of_local 𝓘(ℝ, Mt k r) hc key
  | obtain ⟨Φ, hΦ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, Mt k r)) hc key
  | obtain ⟨Φ, hΦ⟩ := exists_contMDiffOn_forall_mem_convex_of_local (I := 𝓘(ℝ, Mt k r)) hc key
  have hΦ0 : ∀ y : Mt k r, y ∉ Metric.closedBall (0 : Mt k r) (R + 1) → Φ y = 0 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h := hΦ y
    try dsimp only at h
    have hyR : ¬ ‖y‖ < R + 1 := not_lt.mpr (by linarith)
    split_ifs at h with hyG hyR'
    · have h' : Φ y = φ y := h
      rw [h']
      exact hout y (by linarith) hyG
    · exact h
  refine ⟨⇑Φ, contMDiff_iff_contDiff.mp Φ.contMDiff,
    HasCompactSupport.intro (isCompact_closedBall (0 : Mt k r) (R + 1)) hΦ0, fun g hg => ?_⟩
  have h := hΦ g
  try dsimp only at h
  split_ifs at h with hg' <;> first | exact h | exact absurd hg hg'
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA

-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_smooth_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:38.713282+00:00
-- url     : https://prove2.me/submissions/b60a2139-5b97-4e13-bfcf-513246c28296

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Theorems.hex_ec.hex_78.Thm_GroundTheory_Automorphic_ArchWhittaker_wProj_mem
import Theorems.hex_c1.hex_01.Thm_GroundTheory_Automorphic_ArchWhittaker_wProj_of_mem
import Theorems.hex_ea.hex_ee.Thm_GroundTheory_Automorphic_ArchWhittaker_norm_wProj_le
import Theorems.hex_8a.hex_d9.Thm_GroundTheory_Automorphic_ArchWhittaker_wProj_sub
import Theorems.hex_95.hex_39.Thm_GroundTheory_Automorphic_ArchWhittaker_isSmoothVector_wProj
import Theorems.hex_78.hex_bc.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_dense_smoothVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {j : ℤ} {x : H} (hx : x ∈ weightSpace σ j) (hx0 : x ≠ 0) :
    ∃ v ∈ weightSpace σ j, v ≠ 0 ∧ hGL2.IsSmoothVector (BanachRep.ofUnitary σ) v := by
  have hd := hGL2.dense_smoothVectors (BanachRep.ofUnitary σ)
  obtain ⟨w, hw, hwx⟩ := Metric.dense_iff.1 hd x ‖x‖ (norm_pos_iff.2 hx0)
  refine ⟨wProj σ j w, wProj_mem σ j w, ?_, isSmoothVector_wProj σ hwx j⟩
  intro h0
  have h1 : ‖wProj σ j (x - w)‖ ≤ ‖x - w‖ := norm_wProj_le σ j (x - w)
  rw [wProj_sub, h0, sub_zero, wProj_of_mem σ hx] at h1
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw
  exact lt_irrefl _ (lt_of_le_of_lt h1 hw)
end GroundTheory.Automorphic.ArchWhittaker

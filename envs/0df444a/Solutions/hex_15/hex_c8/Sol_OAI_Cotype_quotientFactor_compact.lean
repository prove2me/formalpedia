-- Prove2me | solution 1 for OAI.Cotype.quotientFactor_compact
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:02:46.771402+00:00
-- url     : https://prove2.me/submissions/22e956dc-73f3-4d1f-ab56-bd7665922e2d

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier
import Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
import Definitions.hex_ab.hex_83.Def_OAI_Analysis_Cotype_WalshExactPairing
import Definitions.hex_cb.hex_0f.Def_OAI_Analysis_Cotype_WalshSymmetry
import Definitions.hex_b2.hex_21.Def_OAI_Analysis_Cotype_CubeCoordinateProjections
import Definitions.hex_39.hex_dc.Def_OAI_Analysis_Cotype_CubeFirstChaos
import Definitions.hex_10.hex_ea.Def_OAI_Analysis_Cotype_FrameOrbit
import Definitions.hex_ea.hex_93.Def_OAI_Analysis_Cotype_BinaryCoordinates
import Definitions.hex_2f.hex_61.Def_OAI_Analysis_Cotype_WalshFrameOrbit
import Definitions.hex_27.hex_b6.Def_OAI_Analysis_Cotype_FrameFeasibility
import Definitions.hex_29.hex_4c.Def_OAI_Analysis_Cotype_EquivariantLifts
import Definitions.hex_27.hex_bb.Def_OAI_Analysis_Cotype_DualAction
import Definitions.hex_10.hex_67.Def_OAI_Analysis_Cotype_EquivariantPairing
import Definitions.hex_73.hex_1f.Def_OAI_Analysis_Cotype_FrameLifts
import Definitions.hex_19.hex_e0.Def_OAI_Analysis_Cotype_L2MomentLifts
import Definitions.hex_31.hex_7e.Def_OAI_Analysis_Cotype_FiniteLevelTower
import Definitions.hex_36.hex_76.Def_OAI_Analysis_Cotype_WeightedCompact
import Definitions.hex_60.hex_b4.Def_OAI_Analysis_Cotype_CompactQuotient

open OAI OAI.Cotype
open scoped BigOperators
variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem h50q_rep (j : H →L[ℝ] X) (x : H ⧸ j.ker) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : H, j.ker.mkQL z = x ∧ ‖z‖ < ‖x‖ + ε := by
  obtain ⟨z, hz, hz'⟩ := Submodule.Quotient.norm_mk_lt x hε
  exact ⟨z, hz, hz'⟩

theorem t_qnorm (j : H →L[ℝ] X) : ‖j.ker.liftQL j le_rfl‖ ≤ ‖j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hε' : 0 < ε / (‖j‖ + 1) := by positivity
  obtain ⟨z, rfl, hz⟩ := h50q_rep j x hε'
  have e : j.ker.liftQL j le_rfl (j.ker.mkQL z) = j z := rfl
  rw [e]
  calc ‖j z‖ ≤ ‖j‖ * ‖z‖ := j.le_opNorm z
    _ ≤ ‖j‖ * (‖j.ker.mkQL z‖ + ε / (‖j‖ + 1)) := mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
    _ < ‖j‖ * ‖j.ker.mkQL z‖ + ε := by
      rw [mul_add]
      have : ‖j‖ * (ε / (‖j‖ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg j]
      linarith

theorem t_qcomp (j : H →L[ℝ] X) (hj : IsCompactOperator j) :
    IsCompactOperator (j.ker.liftQL j le_rfl) := by
  refine ⟨closure (j '' Metric.ball 0 2), hj.isCompact_closure_image_ball 2,
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : H ⧸ j.ker) one_pos) ?_⟩
  intro x hx
  apply subset_closure
  rw [mem_ball_zero_iff] at hx
  obtain ⟨z, rfl, hz⟩ := h50q_rep j x one_pos
  exact ⟨z, by rw [mem_ball_zero_iff]; linarith, rfl⟩

theorem solution (j : H →L[ℝ] X) (hj : IsCompactOperator j) :
    IsCompactOperator (quotientFactor j) := by
  exact t_qcomp j hj


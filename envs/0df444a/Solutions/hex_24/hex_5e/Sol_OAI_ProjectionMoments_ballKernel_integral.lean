-- Prove2me | solution 1 for OAI.ProjectionMoments.ballKernel_integral
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T18:24:49.705979+00:00
-- url     : https://prove2.me/submissions/0c02de64-1b70-4079-8a49-263ed8a518c6

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments
import Definitions.hex_57.hex_1d.Def_OAI_Probability_ProjectionMoments_Graph

open OAI OAI.ProjectionMoments
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology
theorem solution (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ y, ballKernel m η y = 1 := by
  have hmeas : MeasurableSet ((WithLp.toLp 2 : (Fin m → ℝ) → Label m) ⁻¹' Metric.closedBall 0 η) :=
    measurableSet_closedBall.preimage (PiLp.volume_preserving_toLp (Fin m)).measurable
  have h1 : (fun y : Fin m → ℝ => ballKernel m η y) =
      ((WithLp.toLp 2 : (Fin m → ℝ) → Label m) ⁻¹' Metric.closedBall 0 η).indicator
        (fun _ => (volume (Metric.closedBall (0 : Label m) η))⁻¹) := by
    funext y; rfl
  rw [h1, lintegral_indicator_const hmeas,
    (PiLp.volume_preserving_toLp (Fin m)).measure_preimage measurableSet_closedBall.nullMeasurableSet]
  apply ENNReal.inv_mul_cancel
  · exact (Metric.measure_closedBall_pos volume 0 hη).ne'
  · exact (isCompact_closedBall (0 : Label m) η).measure_lt_top.ne

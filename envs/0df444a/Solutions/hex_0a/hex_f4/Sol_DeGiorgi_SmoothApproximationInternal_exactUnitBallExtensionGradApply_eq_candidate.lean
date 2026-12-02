-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exactUnitBallExtensionGradApply_eq_candidate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:29.645168+00:00
-- url     : https://prove2.me/submissions/393184e0-3ba0-449b-9e79-b4360ff40cec

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (i : Fin d) :
    exactUnitBallExtensionGradApply (d := d) ψ i =
      fun x => smoothUnitBallExtensionGradCandidate (d := d) ψ x i := by
  classical
  funext x
  by_cases hxball : x ∈ Metric.ball (0 : E) 1
  · have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
    simp [exactUnitBallExtensionGradApply, smoothUnitBallExtensionGradCandidate,
      smoothUnitBallExtensionFDerivCandidate, hxball, hlt, PiLp.toLp_apply]
  · by_cases hOuter : x ∈ unitBallOuterShell (d := d)
    · have hnotlt : ¬ ‖x‖ < 1 := by
        intro hlt
        exact hxball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply,
        smoothUnitBallExtensionGradCandidate, smoothUnitBallExtensionFDerivCandidate,
        hxball, hOuter, hnotlt, PiLp.toLp_apply]
    · have hnotlt : ¬ ‖x‖ < 1 := by
        intro hlt
        exact hxball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply,
        smoothUnitBallExtensionGradCandidate, smoothUnitBallExtensionFDerivCandidate,
        hxball, hOuter, hnotlt, PiLp.toLp_apply]
end DeGiorgi.SmoothApproximationInternal

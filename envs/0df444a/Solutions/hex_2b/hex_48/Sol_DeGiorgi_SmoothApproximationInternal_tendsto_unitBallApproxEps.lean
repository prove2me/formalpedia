-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_unitBallApproxEps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:32.629193+00:00
-- url     : https://prove2.me/submissions/b5423206-822d-4662-8013-46a51d4e20f6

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
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution :
    Tendsto (fun n => unitBallApproxEps n) atTop (nhds 0) := by
  unfold unitBallApproxEps
  have hbase : Tendsto (fun n : ℕ => n + 5) atTop atTop := tendsto_add_atTop_nat 5
  have h :=
    ((tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0)).comp hbase)
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun n => by
    change ((((n + 5 : ℕ) : ℝ))⁻¹) = (((n : ℝ) + 5)⁻¹)
    norm_num [Nat.cast_add]
end DeGiorgi.SmoothApproximationInternal

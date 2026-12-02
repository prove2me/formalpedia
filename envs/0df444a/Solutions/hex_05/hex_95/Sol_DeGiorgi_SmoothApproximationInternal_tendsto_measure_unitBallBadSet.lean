-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_measure_unitBallBadSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:25.482921+00:00
-- url     : https://prove2.me/submissions/bf02e385-c414-4e00-bc9b-1f87347b3b64

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_a4.hex_6e.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_measure_unitBallBadAnnulusOne
import Theorems.hex_8f.hex_17.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_measure_unitBallBadAnnulusTwo
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add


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
    Tendsto (fun n => volume (unitBallBadSet (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have hle :
      (fun n => volume (unitBallBadSet (d := d) (unitBallApproxEps n))) ≤
        fun n =>
          volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) +
            volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) := by
    intro n
    exact measure_union_le _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞))
    (h := fun n =>
      volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) +
        volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)))
    tendsto_const_nhds
    ?_
    (fun _ => bot_le)
    hle
  simpa [unitBallBadSet] using
    (tendsto_measure_unitBallBadAnnulusOne (d := d)).add
      (tendsto_measure_unitBallBadAnnulusTwo (d := d))
end DeGiorgi.SmoothApproximationInternal

-- Prove2me | solution 1 for DeGiorgi.superExactTestCutoff_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:06:25.78818+00:00
-- url     : https://prove2.me/submissions/6d9b02ba-06f5-40cb-b4c0-caefe62f341a

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε a s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (superExactTestCutoff η u ε a) ⊆ Metric.ball (0 : E) s :=
by
  change
    tsupport (fun x => η x * superExactPowerCutoff η u ε a x) ⊆ Metric.ball (0 : E) s
  exact
    (tsupport_mul_subset_left
      (f := η) (g := fun x => superExactPowerCutoff η u ε a x)).trans hη_sub_ball
end DeGiorgi

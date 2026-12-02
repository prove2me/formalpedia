-- Prove2me | solution 1 for DeGiorgi.moserPowerCutoff_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:51.913934+00:00
-- url     : https://prove2.me/submissions/606784ca-6e7d-4d89-b4c8-3972ad4fdb35

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserPowerCutoff (d := d) η u p) ⊆ Metric.ball (0 : E) s := by
  exact (tsupport_mul_subset_left
    (f := η) (g := fun x => |max (u x) 0| ^ (p / 2))).trans hη_sub_ball
end DeGiorgi

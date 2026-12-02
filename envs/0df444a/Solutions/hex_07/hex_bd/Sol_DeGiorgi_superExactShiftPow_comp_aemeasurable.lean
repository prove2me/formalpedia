-- Prove2me | solution 1 for DeGiorgi.superExactShiftPow_comp_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:06:20.130247+00:00
-- url     : https://prove2.me/submissions/c6279d7d-6c06-4f1f-bce5-4aee35a78498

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
    {Ω : Set E} {u : E → ℝ} {ε a : ℝ}
    (hε : 0 < ε) (hu : MemW1pWitness 2 u Ω) :
    AEMeasurable (fun x => superExactShiftPow ε a (u x)) (volume.restrict Ω) := by
  exact
    ((superExactShiftPow_contDiff (ε := ε) (a := a) hε).continuous.measurable).comp_aemeasurable
      hu.memLp.aestronglyMeasurable.aemeasurable
end DeGiorgi

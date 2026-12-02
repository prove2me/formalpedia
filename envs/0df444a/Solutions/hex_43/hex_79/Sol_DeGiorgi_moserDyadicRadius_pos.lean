-- Prove2me | solution 1 for DeGiorgi.moserDyadicRadius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:46.740255+00:00
-- url     : https://prove2.me/submissions/a33a4c1d-76e0-41d6-b961-20c4067654cb

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    0 < moserDyadicRadius n := by
  unfold moserDyadicRadius
  positivity
end DeGiorgi

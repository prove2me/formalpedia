-- Prove2me | solution 1 for DeGiorgi.eq_zero_of_not_mem_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:45.691569+00:00
-- url     : https://prove2.me/submissions/e4edcb49-b09f-4ed5-9960-1b1bd3fc25e0

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hfx
  exact hx (subset_tsupport f (Function.mem_support.mpr hfx))
end DeGiorgi

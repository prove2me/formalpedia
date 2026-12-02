-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneBlend_eq_one_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:38.772085+00:00
-- url     : https://prove2.me/submissions/38f7ae54-a370-4f56-bdc1-c2403efb4311

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore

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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : 1 + ε ≤ ‖x‖) :
    sphereOneBlend (d := d) ε x = 1 := by
  unfold sphereOneBlend
  unfold myCutoff
  have hnonpos : ((1 + ε) - ‖x‖) / ((1 + ε) - (1 - ε)) ≤ 0 := by
    have hden : 0 < (1 + ε) - (1 - ε) := by linarith
    have hnum : (1 + ε) - ‖x‖ ≤ 0 := sub_nonpos.mpr hx
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  simpa using Real.smoothTransition.zero_of_nonpos hnonpos
end DeGiorgi.SmoothApproximationInternal

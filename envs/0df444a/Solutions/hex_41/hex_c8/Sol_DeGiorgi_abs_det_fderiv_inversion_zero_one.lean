-- Prove2me | solution 1 for DeGiorgi.abs_det_fderiv_inversion_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:05:05.836164+00:00
-- url     : https://prove2.me/submissions/008eb829-7324-4472-9867-fb8ff680087d

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_d7.hex_3a.Thm_P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / ‖x‖) ^ 2) ^ d := by
  simpa [dist_zero_right, finrank_euclideanSpace_fin] using
    abs_det_fderiv_inversion_zero_one' (d := d) hx
end DeGiorgi

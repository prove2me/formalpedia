-- Prove2me | solution 1 for DeGiorgi.moserRadius_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:54:39.645888+00:00
-- url     : https://prove2.me/submissions/18d1994f-e8b8-4154-835d-b58bf9c10259

import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Definitions.hex_55.hex_d3.Def_DeGiorgi_MoserIteration_Linfty

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    (1 / 2 : ℝ) < moserRadius n := by
  rw [moserRadius]
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith
end DeGiorgi

-- Prove2me | solution 2 for DeGiorgi.affine_scale_measure_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:02.717149+00:00
-- url     : https://prove2.me/submissions/eac49b6c-38d0-47cc-98f3-bbbbb49156a4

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
theorem solution
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) ≠ 0 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold ENNReal.ofReal; try unfold Module.finrank; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)

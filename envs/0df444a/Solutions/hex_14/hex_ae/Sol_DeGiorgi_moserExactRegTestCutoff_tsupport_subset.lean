-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestCutoff_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:40.854177+00:00
-- url     : https://prove2.me/submissions/fbed1b8a-af88-4059-b725-0bcdaf93cce3

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε N p : ℝ}
    (hη_sub : tsupport η ⊆ Metric.ball (0 : E) 1) :
    tsupport (moserExactRegTestCutoff η u ε N p) ⊆ Metric.ball (0 : E) 1 := by
  exact (tsupport_mul_subset_left
    (f := η) (g := fun x => η x * moserExactRegTestPow ε N p (max (u x) 0))).trans hη_sub
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.moserDecayRatio_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:51.775094+00:00
-- url     : https://prove2.me/submissions/16f51a6e-f94e-40ae-b0e7-2155c2c41600

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (_hd : 2 < (d : ℝ)) :
    moserDecayRatio d < 1 := by
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [moserDecayRatio]
  have : ((d : ℝ) - 2) < (d : ℝ) := by linarith
  exact (div_lt_one hd_pos).2 this
end DeGiorgi

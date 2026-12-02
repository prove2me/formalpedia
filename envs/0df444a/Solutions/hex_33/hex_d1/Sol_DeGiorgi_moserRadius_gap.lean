-- Prove2me | solution 1 for DeGiorgi.moserRadius_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:33.493577+00:00
-- url     : https://prove2.me/submissions/4320540d-c0de-4799-99e5-349f9f195305

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    moserRadius n - moserRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by
  rw [moserRadius, moserRadius]
  rw [pow_succ]
  field_simp
  ring_nf
end DeGiorgi

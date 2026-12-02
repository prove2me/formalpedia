-- Prove2me | solution 1 for DeGiorgi.moserExponentSeq_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:38.473499+00:00
-- url     : https://prove2.me/submissions/1ff650dc-f0eb-40ae-b7a9-0efaf9cf9eb1

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    0 < moserExponentSeq d p₀ n := by
  rw [moserExponentSeq]
  exact mul_pos hp₀ (pow_pos (moserChi_pos (d := d) hd) n)
end DeGiorgi

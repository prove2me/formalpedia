-- Prove2me | solution 1 for DeGiorgi.moserExponentSeq_ge_initial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:42:10.658763+00:00
-- url     : https://prove2.me/submissions/81015391-0421-4b6d-8d15-8a7d1a18da5a

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_d2.hex_c1.Thm_DeGiorgi_one_le_moserChi

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (n : ℕ) :
    p₀ ≤ moserExponentSeq d p₀ n := by
  rw [moserExponentSeq]
  have hpow_ge : 1 ≤ moserChi d ^ n := by
    exact one_le_pow₀ (one_le_moserChi (d := d) hd)
  nlinarith
end DeGiorgi

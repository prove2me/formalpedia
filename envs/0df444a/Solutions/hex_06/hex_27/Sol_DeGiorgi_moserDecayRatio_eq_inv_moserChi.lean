-- Prove2me | solution 1 for DeGiorgi.moserDecayRatio_eq_inv_moserChi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:36.20415+00:00
-- url     : https://prove2.me/submissions/9f7ef290-0ed7-4cc2-a4ab-a6756ee0aa2c

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    moserDecayRatio d = (moserChi d)⁻¹ := by
  rw [moserDecayRatio, moserChi]
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne d)
  have hdm2_ne : (d : ℝ) - 2 ≠ 0 := by
    linarith
  field_simp [hd_ne, hdm2_ne]
end DeGiorgi

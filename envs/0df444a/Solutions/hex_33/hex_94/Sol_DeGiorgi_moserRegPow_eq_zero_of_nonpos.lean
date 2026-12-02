-- Prove2me | solution 1 for DeGiorgi.moserRegPow_eq_zero_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:54.143157+00:00
-- url     : https://prove2.me/submissions/ca9964b1-a35c-4448-9636-5260288fc2ca

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_c5.hex_90.Thm_DeGiorgi_moserSmoothClip_eq_zero_of_nonpos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : t ≤ 0) :
    moserRegPow ε N p t = 0 := by
  rw [moserRegPow, moserSmoothClip_eq_zero_of_nonpos (ε := ε) (N := N) hε hN ht]
  ring_nf
end DeGiorgi

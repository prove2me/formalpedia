-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:22.632603+00:00
-- url     : https://prove2.me/submissions/be69b004-53a4-4d0f-a670-f77818c4afb7

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_a6.hex_a1.Thm_DeGiorgi_moserExactRegPow_eq_shifted_of_nonneg_le_N


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    moserExactRegPow ε N p 0 = 0 := by
  rw [moserExactRegPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε le_rfl hN]
  ring_nf
end DeGiorgi

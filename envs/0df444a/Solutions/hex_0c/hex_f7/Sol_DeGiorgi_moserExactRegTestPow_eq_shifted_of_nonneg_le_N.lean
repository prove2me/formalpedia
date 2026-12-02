-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_eq_shifted_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:11.177161+00:00
-- url     : https://prove2.me/submissions/6e8ef037-f523-4707-818a-7a93c8216dc5

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_10.hex_be.Thm_DeGiorgi_moserExactInput_eq_self_of_nonneg_le_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserExactRegTestPow ε N p t = (ε + t) ^ (p - 1) - ε ^ (p - 1) := by
  rw [moserExactRegTestPow, moserExactInput_eq_self_of_nonneg_le_N (ε := ε) hε ht0 htN]
end DeGiorgi

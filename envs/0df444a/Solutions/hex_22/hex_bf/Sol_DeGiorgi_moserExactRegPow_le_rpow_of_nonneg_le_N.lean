-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_le_rpow_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:42.322231+00:00
-- url     : https://prove2.me/submissions/1b18d252-4688-42cb-b0ad-9a82de6d713f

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
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) (_hp : 0 < p) :
    moserExactRegPow ε N p t ≤ (ε + t) ^ (p / 2) := by
  rw [moserExactRegPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε ht0 htN]
  have : 0 ≤ ε ^ (p / 2) := Real.rpow_nonneg hε.le (p / 2)
  linarith
end DeGiorgi

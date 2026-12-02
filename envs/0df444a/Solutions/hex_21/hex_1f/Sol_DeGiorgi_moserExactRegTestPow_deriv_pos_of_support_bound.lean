-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_pos_of_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:36.157543+00:00
-- url     : https://prove2.me/submissions/f5e0ee35-2deb-4b07-b1fc-481b697f7868

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_94.hex_11.Thm_DeGiorgi_moserExactRegTestPow_deriv_pos_of_nonneg_lt_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hp : 1 < p)
    (hbound : max (u x) 0 < N) :
    0 < deriv (moserExactRegTestPow ε N p) (max (u x) 0) := by
  exact moserExactRegTestPow_deriv_pos_of_nonneg_lt_N
    (ε := ε) (N := N) (p := p) hε hp (le_max_right _ _) hbound
end DeGiorgi

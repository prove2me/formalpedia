-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_eq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:31.444444+00:00
-- url     : https://prove2.me/submissions/e27e0554-55a2-4975-b13f-c377892a09dc

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_f2.hex_26.Thm_DeGiorgi_moserExactRegTestPow_hasDerivAt_shifted

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    deriv (moserExactRegTestPow ε N p) t = (p - 1) * (ε + t) ^ (p - 2) :=
  (moserExactRegTestPow_hasDerivAt_shifted (ε := ε) (N := N) (p := p) hε ht0 htN).deriv
end DeGiorgi

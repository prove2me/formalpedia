-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:40.006448+00:00
-- url     : https://prove2.me/submissions/862627fb-a769-4e91-bfda-f2d8b628640e

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_0c.hex_f7.Thm_DeGiorgi_moserExactRegTestPow_eq_shifted_of_nonneg_le_N


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) (hp : 1 < p) :
    0 ≤ moserExactRegTestPow ε N p t := by
  rw [moserExactRegTestPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε ht0 htN]
  refine sub_nonneg.mpr ?_
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
end DeGiorgi

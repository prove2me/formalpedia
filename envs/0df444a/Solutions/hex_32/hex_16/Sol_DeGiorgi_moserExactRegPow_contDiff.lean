-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:37.38018+00:00
-- url     : https://prove2.me/submissions/630d1ce8-0fa0-426a-be6d-853ade416f05

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_a5.hex_64.Thm_DeGiorgi_moserExactInput_contDiff
import Theorems.hex_62.hex_be.Thm_DeGiorgi_moserExactBase_ne_zero
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactRegPow ε N p) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ε + moserExactInput ε N t) := by
    exact contDiff_const.add (moserExactInput_contDiff (ε := ε) (N := N) hε)
  exact (hbase.rpow_const_of_ne (moserExactBase_ne_zero (ε := ε) (N := N) hε hN)).sub contDiff_const
end DeGiorgi

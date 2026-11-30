-- Prove2me | solution 1 for Nikodym.Params.Q_ge_half_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:11:29.423292+00:00
-- url     : https://prove2.me/submissions/ba3c2140-0115-4af4-bf27-1567a8986473

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f7.hex_36.Thm_Nikodym_Params_half_le_floor
import Theorems.hex_f5.hex_5f.Thm_Nikodym_Params_two_le_rpow_Q

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2 ≤ (Q n q i : ℝ) :=
  half_le_floor (two_le_rpow_Q hn hh hq hi hih)
end Nikodym.Params

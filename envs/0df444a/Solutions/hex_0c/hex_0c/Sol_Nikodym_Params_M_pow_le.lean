-- Prove2me | solution 1 for Nikodym.Params.M_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:51:46.930315+00:00
-- url     : https://prove2.me/submissions/6ad857c4-576c-4fbc-bed1-be4316fd2512

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_2c.hex_d0.Thm_Nikodym_Params_floor_root_pow_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) : M n q ^ n ≤ q := by
  have := hq
  simpa [M, one_div] using floor_root_pow_le (q := q) (ne_zero_of_one_le hn)
end Nikodym.Params

-- Prove2me | solution 1 for Nikodym.LowerBound.r_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:18.906017+00:00
-- url     : https://prove2.me/submissions/36c45576-5413-4527-a6e2-ca4f90198e5a

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
namespace Nikodym.LowerBound
theorem _root_.solution (a M L q : ℕ) (hL : 0 < L) (hM : 0 < M)
    (hq : (a + 1) * M ≤ q * L) :
    a * M / L + 1 ≤ q := by
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hL]
  exact (Nat.mul_lt_mul_of_pos_right a.lt_succ_self hM).trans_le hq
end Nikodym.LowerBound

-- Prove2me | solution 1 for Nikodym.rpow_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:21.215671+00:00
-- url     : https://prove2.me/submissions/9bdae600-b96e-4aa2-a52c-e634cf400774

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution {q c ε a s : ℝ} (hq : 1 ≤ q) (hs : s ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    q ^ (a - ε) ≤ c * q ^ (a - s) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  rw [show a - ε = a - s + (s - ε) by ring, rpow_add hqpos, mul_comm (q ^ (a - s))]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hqpos.le _)
  calc
    q ^ (s - ε) ≤ q ^ (-(ε / 2)) := rpow_le_rpow_of_exponent_le hq (by linarith)
    _ ≤ c := hc
end Nikodym

-- Prove2me | solution 1 for Nikodym.LowerBound.T_le_U
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:55:27.782095+00:00
-- url     : https://prove2.me/submissions/545cd1ee-85ef-4758-aae3-192c9ba3ea6a

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
section
namespace Nikodym.LowerBound
open Finset
private theorem one_le_r {d r : ℕ} (hd : 2 ≤ d) (hr : 8 * d ^ 2 ≤ r) : 1 ≤ r := by
  have hdpos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  exact (Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos hdpos))).trans hr
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
namespace Nikodym.LowerBound
theorem _root_.solution {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r) :
    r * (q - 1) - 1 ≤ q * (r - 1) + d * (q - 1) := by
  have hr1 := one_le_r hd hr
  have hq1 : 1 ≤ q := (by decide : 1 ≤ 2).trans hq
  have hd1 : 1 ≤ d := (by decide : 1 ≤ 2).trans hd
  set q' := q - 1
  set r' := r - 1
  have hqeq : q = q' + 1 := (Nat.sub_add_cancel hq1).symm
  have hreq : r = r' + 1 := (Nat.sub_add_cancel hr1).symm
  rw [hqeq, hreq, Nat.sub_le_iff_le_add, Nat.add_one_mul, Nat.add_one_mul]
  -- `r' * q' + q' ≤ q' * r' + r' + d * q' + 1`
  rw [Nat.mul_comm r' q']
  have hqq : q' ≤ d * q' := Nat.le_mul_of_pos_left q' hd1
  omega
end Nikodym.LowerBound

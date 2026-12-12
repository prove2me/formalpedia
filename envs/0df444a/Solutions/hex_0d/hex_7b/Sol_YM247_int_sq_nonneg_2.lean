-- Prove2me | solution 2 for YM247.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:22:22.48068+00:00
-- url     : https://prove2.me/submissions/a7465e16-df35-4702-9eaf-109c72b84844

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (a : Int) : 0 ≤ a * a := by
  have h : a * a = (a.natAbs * a.natAbs : Nat) := by
    have := Int.natAbs_mul_self (a := a)
    omega
  rw [h]
  exact Int.natCast_nonneg _

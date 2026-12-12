-- Prove2me | solution 1 for IntervalOrderBalance.iv_down_subset
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:20:06.114+00:00
-- url     : https://prove2.me/submissions/84611e0f-38a4-49e8-b003-780da870e601

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution {a b z : Int × Int} (hl : a.1 ≤ b.1) (hza : ivLt z a) :
    ivLt z b :=
  Int.lt_of_lt_of_le hza hl

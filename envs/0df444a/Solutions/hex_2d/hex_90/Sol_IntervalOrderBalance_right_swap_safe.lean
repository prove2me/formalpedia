-- Prove2me | solution 1 for IntervalOrderBalance.right_swap_safe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:20:56.797872+00:00
-- url     : https://prove2.me/submissions/23f98164-9a20-4fd8-828c-c2c8d7d55ac3

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_8b.hex_2f.Thm_IntervalOrderBalance_iv_up_subset

open IntervalOrderBalance

theorem solution {x y z : Int × Int} (hr : y.2 ≤ x.2) (hny : ¬ ivLt y z) :
    ¬ ivLt x z :=
  fun hxz => hny (iv_up_subset hr hxz)

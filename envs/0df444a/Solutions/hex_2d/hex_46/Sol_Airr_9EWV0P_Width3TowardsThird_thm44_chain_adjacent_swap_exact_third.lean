-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm44_chain_adjacent_swap_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:34:24.695835+00:00
-- url     : https://prove2.me/submissions/11e16550-9a94-4eb1-8a63-2d3405cafc49

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (S p_pre p_mid p_post d : Int)
    (hsum : p_pre + p_mid + p_post = S)
    (hpre : p_pre ≤ d) (hpost : p_post ≤ d) (hswap : p_mid ≤ p_pre) :
    S ≤ 3 * d := by omega

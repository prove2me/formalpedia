-- Prove2me | solution 1 for BealCycle13.sophie_germain_trace_collapse_ell_5_11_23_41_53
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:40:28.553191+00:00
-- url     : https://prove2.me/submissions/a6beb76f-fe7c-4ee6-9d27-663374b741be

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    ([5, 11, 23, 41, 53] : List Nat).all verifySGTraceCollapse = true := by
  decide

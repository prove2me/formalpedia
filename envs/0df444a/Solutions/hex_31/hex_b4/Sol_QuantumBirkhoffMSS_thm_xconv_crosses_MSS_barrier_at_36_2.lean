-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_xconv_crosses_MSS_barrier_at_36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:42:58.452187+00:00
-- url     : https://prove2.me/submissions/9b02e4d2-7351-44e8-84fc-ca318a743c65

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
open QuantumBirkhoffMSS
theorem solution (n : Int) :
    n * 16 - 4 * (n - 2) * 4 - (n - 4) = 36 - n := by
  ring

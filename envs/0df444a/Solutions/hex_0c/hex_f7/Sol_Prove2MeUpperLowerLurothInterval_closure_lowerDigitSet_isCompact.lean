-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:29:58.473025+00:00
-- url     : https://prove2.me/submissions/d3795b8b-b5ba-4016-b703-6a7b5bd3ed4e

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    IsCompact (closure (lowerDigitSet k)) := by
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_lowerDigitSet_subset_Icc k hk)

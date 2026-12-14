-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeVigintetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:37:56.007002+00:00
-- url     : https://prove2.me/submissions/76665da2-a209-41d2-8027-b01d59be837d

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option maxHeartbeats 120000
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m := by
  try intros
  first | positivity | exact mul_self_nonneg _ | exact sq_nonneg _ | norm_num | omega | linarith | exact le_rfl | exact bot_le | simp_all

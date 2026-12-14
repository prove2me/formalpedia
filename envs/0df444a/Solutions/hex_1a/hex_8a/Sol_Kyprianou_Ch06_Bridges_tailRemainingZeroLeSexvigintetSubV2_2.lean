-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeSexvigintetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:48:49.30599+00:00
-- url     : https://prove2.me/submissions/d5a173a1-b569-4965-8eae-4c631fd226fb

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option maxHeartbeats 120000
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 := by
  try intros
  first | positivity | exact mul_self_nonneg _ | exact sq_nonneg _ | norm_num | omega | linarith | exact le_rfl | exact bot_le | simp_all

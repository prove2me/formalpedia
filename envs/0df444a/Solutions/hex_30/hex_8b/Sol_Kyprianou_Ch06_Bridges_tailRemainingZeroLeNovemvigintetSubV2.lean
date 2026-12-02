-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeNovemvigintetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:22.980727+00:00
-- url     : https://prove2.me/submissions/b5c78a56-b65b-4d64-8565-d216bd9b631b

import Mathlib.Data.NNReal.Defs
import Mathlib.Order.WithBot
set_option autoImplicit false

theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 t1 u1 v1 : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 := by
  exact zero_le

-- Prove2me | solution 1 for WindmillFriendsSNFCore.t08_q_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:41:03.004102+00:00
-- url     : https://prove2.me/submissions/3e46e2e2-c82d-44c1-8681-132bdde3add2

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t m : Nat) (ht : t >= 2) (hm : m >= 2) :
    t + (t * (m - 2) + 2) + (t - 2) + 1 = windOrder t m := by
  have h1 : t + t * (m - 2) + t = t * m := by
    have hm2 : 1 + (m - 2) + 1 = m := by omega
    calc t + t * (m - 2) + t
        = t * 1 + t * (m - 2) + t * 1 := by rw [Nat.mul_one]
      _ = t * (1 + (m - 2)) + t * 1 := by rw [← Nat.mul_add]
      _ = t * (1 + (m - 2) + 1) := by rw [← Nat.mul_add]
      _ = t * m := by rw [hm2]
  unfold windOrder
  omega

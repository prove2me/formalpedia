-- Prove2me | solution 2 for MacWilliamsChi2Coding.pless_variance_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:36:03.870493+00:00
-- url     : https://prove2.me/submissions/62c39703-adb4-493a-ae3b-6e7ce7e77c3b

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q A1p A2p qE1 q2E2 : Int)
    (h1 : qE1 = n * (q - 1) - A1p)
    (h2 : 2 * A2p = q2E2 + (q - 2 - 2 * n * (q - 1)) * qE1 + n * (n - 1) * ((q - 1) * (q - 1))) :
    q2E2 - qE1 * qE1 = n * (q - 1) + 2 * A2p + (q - 2) * A1p - A1p * A1p := by
  let B : Int := n * (q - 1)
  have hB : n * (q - 1) = B := rfl
  have h1' : qE1 = B - A1p := h1
  have h2' : 2 * A2p = q2E2 + ((q - 2) - 2 * B) * (B - A1p) + n * (n - 1) * ((q - 1) * (q - 1)) := by
    rw [h1'] at h2
    have ha : q - 2 - 2 * n * (q - 1) = (q - 2) - 2 * B := by
      have : 2 * n * (q - 1) = 2 * B := Int.mul_assoc 2 n (q - 1)
      omega
    rw [← ha]
    exact h2
  have he1 : (B - A1p) * (B - A1p) = B * B - 2 * (B * A1p) + A1p * A1p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm A1p B]
    omega
  have he2 : ((q - 2) - 2 * B) * (B - A1p) =
      (q - 2) * B - (q - 2) * A1p - 2 * (B * B) + 2 * (B * A1p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 B B, Int.mul_assoc 2 B A1p]
    omega
  have he3 : n * (n - 1) * ((q - 1) * (q - 1)) = B * B - (q - 1) * B := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    have ha : n * n * ((q - 1) * (q - 1)) = B * B := by
      calc
        n * n * ((q - 1) * (q - 1))
            = n * (n * ((q - 1) * (q - 1))) := Int.mul_assoc _ _ _
        _   = n * ((q - 1) * (n * (q - 1))) := by
                rw [← Int.mul_assoc n (q - 1) (q - 1), Int.mul_comm n (q - 1), Int.mul_assoc,
                    Int.mul_comm (q - 1) n]
        _   = (n * (q - 1)) * (n * (q - 1)) := (Int.mul_assoc _ _ _).symm
    have hb : n * ((q - 1) * (q - 1)) = (q - 1) * B := by
      rw [← Int.mul_assoc, Int.mul_comm n (q - 1), Int.mul_assoc]
    rw [ha, hb]
  have he4 : (q - 2) * B - (q - 1) * B = -B := by
    rw [← Int.sub_mul]
    have : q - 2 - (q - 1) = -1 := by omega
    rw [this]
    omega
  rw [h1', he1]
  rw [he2, he3] at h2'
  omega

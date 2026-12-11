-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm12_stam_optimal_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:16:37.603598+00:00
-- url     : https://prove2.me/submissions/448151ac-dd67-4798-bec3-25010f23ea9d

theorem solution (P Q : Int) :
    Q * Q * P + P * P * Q = P * Q * (P + Q) := by
  rw [Int.mul_add]
  have h1 : Q * Q * P = P * Q * Q := by
    rw [Int.mul_comm (Q * Q) P, ← Int.mul_assoc]
  have h2 : P * P * Q = P * Q * P := by
    calc P * P * Q = P * (P * Q) := Int.mul_assoc P P Q
      _ = P * (Q * P) := by rw [Int.mul_comm P Q]
      _ = P * Q * P := (Int.mul_assoc P Q P).symm
  rw [h1, h2]
  omega

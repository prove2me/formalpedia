-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_eigenprojection_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:37:51.645337+00:00
-- url     : https://prove2.me/submissions/8227534d-c482-49e5-9930-fef931e3ee99

theorem solution (p1 m1 p2 m2 : Int) :
    -((p1 - m1) * (p2 - m2)) + (p1 + m1) * (p2 + m2) = 2 * (p1 * m2 + m1 * p2) := by
  have h1 : (p1 - m1) * (p2 - m2) = p1 * p2 - p1 * m2 - m1 * p2 + m1 * m2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (p1 + m1) * (p2 + m2) = p1 * p2 + p1 * m2 + m1 * p2 + m1 * m2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2]
  omega

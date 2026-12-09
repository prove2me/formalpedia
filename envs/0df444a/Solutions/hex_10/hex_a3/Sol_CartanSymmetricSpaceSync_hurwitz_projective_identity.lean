-- Prove2me | solution 1 for CartanSymmetricSpaceSync.hurwitz_projective_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:39:03.003945+00:00
-- url     : https://prove2.me/submissions/4e4ec6aa-cd70-44fb-8966-f8ce322f43d3

theorem solution (beta u s2 : Int) :
    4 * beta * (s2 * s2) + 4 * (beta - 2) * (s2 * (u - s2)) =
    4 * (beta - 2) * (u * s2) + 8 * (s2 * s2) := by
  have h1 : s2 * (u - s2) = u * s2 - s2 * s2 := by
    rw [Int.mul_sub, Int.mul_comm s2 u]
  have h2 : 4 * (beta - 2) = 4 * beta - 8 := by omega
  have h3 : (4 * beta - 8) * (s2 * s2) = 4 * beta * (s2 * s2) - 8 * (s2 * s2) := by
    rw [Int.sub_mul]
  rw [h1, Int.mul_sub, h2, h3]
  omega

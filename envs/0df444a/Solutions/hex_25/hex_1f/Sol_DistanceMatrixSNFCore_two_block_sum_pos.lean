-- Prove2me | solution 1 for DistanceMatrixSNFCore.two_block_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:50:02.018458+00:00
-- url     : https://prove2.me/submissions/f779b35a-89e3-47d8-ba8e-5d5b5bc5a93d

theorem solution (a1 c1 a2 c2 : Nat)
    (ha1 : a1 ≥ 1) (hc1 : c1 ≥ 1) (ha2 : a2 ≥ 1) (hc2 : c2 ≥ 1) :
    a1 * c2 + a2 * c1 ≥ 2 := by
  have h1 : a1 * c2 ≥ 1 := Nat.mul_pos ha1 hc2
  have h2 : a2 * c1 ≥ 1 := Nat.mul_pos ha2 hc1
  omega

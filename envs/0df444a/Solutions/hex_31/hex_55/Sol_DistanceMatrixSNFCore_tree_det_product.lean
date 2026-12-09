-- Prove2me | solution 1 for DistanceMatrixSNFCore.tree_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:47:42.830428+00:00
-- url     : https://prove2.me/submissions/7cbfeabb-e924-451c-be9b-f85f21dc9ec1

theorem solution (m : Nat) (hm : m ≥ 2) :
    2 ^ (m - 2) * (2 * m) = m * 2 ^ (m - 1) := by
  have hpow : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, Nat.pow_succ]
  rw [hpow]
  have h1 : 2 ^ (m - 2) * (2 * m) = 2 ^ (m - 2) * 2 * m := by
    rw [Nat.mul_assoc]
  rw [h1, Nat.mul_comm (2 ^ (m - 2) * 2) m]

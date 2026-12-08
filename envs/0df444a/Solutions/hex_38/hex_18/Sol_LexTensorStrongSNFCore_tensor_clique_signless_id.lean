-- Prove2me | solution 1 for LexTensorStrongSNFCore.tensor_clique_signless_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:01:21.142604+00:00
-- url     : https://prove2.me/submissions/a7986b1b-6806-45fe-bbf1-a4db3da771a2

theorem solution (d a m : Int) :
    ((m - 1) * d - a) + m * a = (m - 1) * (d + a) := by
  rw [Int.mul_add, Int.sub_mul m 1 a, Int.one_mul]
  omega

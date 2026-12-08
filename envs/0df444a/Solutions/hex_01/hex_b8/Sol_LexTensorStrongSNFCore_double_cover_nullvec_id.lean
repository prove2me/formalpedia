-- Prove2me | solution 1 for LexTensorStrongSNFCore.double_cover_nullvec_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:01:38.124187+00:00
-- url     : https://prove2.me/submissions/3e5875d7-686b-43bc-865c-497fcd8a2785

theorem solution (d : Int) :
    (-d) * 2 + (d + d) * 1 = 0 := by
  rw [Int.neg_mul, Int.mul_one]
  omega

-- Prove2me | solution 1 for UnitaryMultFiniteFree.mul_four_rearrange
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:13:45.026354+00:00
-- url     : https://prove2.me/submissions/dbd33a1f-b7ad-4bb6-bff1-0319b96a0a03

theorem solution (a x b y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by
  rw [Int.mul_assoc a x (b * y), ← Int.mul_assoc x b y, Int.mul_comm x b,
      Int.mul_assoc b x y, ← Int.mul_assoc a b (x * y)]

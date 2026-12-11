-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm05_curvature_trichotomy_S1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:15:02.593265+00:00
-- url     : https://prove2.me/submissions/f5958121-3e69-41de-99ef-f62b682d9ee9

theorem solution (sA cA sB cB : Int)
    (hA : sA + cA = 1) (hB : sB + cB = 1) :
    (1 - cA * cB) - (sA * cB + cA * sB) = sA * sB := by
  have hcA : cA = 1 - sA := by omega
  have hcB : cB = 1 - sB := by omega
  rw [hcA, hcB]
  have h1 : (1 - sA) * (1 - sB) = 1 - sB - sA + sA * sB := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    omega
  have h2 : sA * (1 - sB) = sA - sA * sB := by
    rw [Int.mul_sub, Int.mul_one]
  have h3 : (1 - sA) * sB = sB - sA * sB := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, h2, h3]
  omega

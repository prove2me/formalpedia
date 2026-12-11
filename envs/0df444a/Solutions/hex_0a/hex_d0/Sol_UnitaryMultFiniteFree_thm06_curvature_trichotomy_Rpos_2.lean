-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm06_curvature_trichotomy_Rpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:15:13.92132+00:00
-- url     : https://prove2.me/submissions/704a9e04-42e5-43be-870c-ef3bb4576a2c

theorem solution (sA cA sB cB : Int)
    (hA : cA - sA = 1) (hB : cB - sB = 1) :
    (cA * cB - 1) - (sA * cB + cA * sB) = -(sA * sB) := by
  have hcA : cA = 1 + sA := by omega
  have hcB : cB = 1 + sB := by omega
  rw [hcA, hcB]
  have h1 : (1 + sA) * (1 + sB) = 1 + sB + sA + sA * sB := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have h2 : sA * (1 + sB) = sA + sA * sB := by
    rw [Int.mul_add, Int.mul_one]
  have h3 : (1 + sA) * sB = sB + sA * sB := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]
  omega

-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm09_n2_compact_unitary_epi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:15:53.225336+00:00
-- url     : https://prove2.me/submissions/076a4026-1041-42f9-869b-07e659aed69f

theorem solution (D x y : Int) :
    D * (D - x) + D * (D - y) - (D - x) * (D - y) = D * D - x * y := by
  have h1 : D * (D - x) = D * D - D * x := Int.mul_sub D D x
  have h2 : D * (D - y) = D * D - D * y := Int.mul_sub D D y
  have h3 : (D - x) * (D - y) = D * D - D * y - x * D + x * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h4 : x * D = D * x := Int.mul_comm x D
  rw [h1, h2, h3, h4]
  omega

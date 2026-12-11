-- Prove2me | solution 2 for F140GrassmannPolarSNF.wq_laplacian_eig_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:49:34.560238+00:00
-- url     : https://prove2.me/submissions/3324f905-df75-4ab8-acaa-ba68995fa01b

theorem solution (q : Int) :
    (q * (q + 1) - (q - 1)) * (q * (q + 1) + (q + 1)) = (q * q + 1) * ((q + 1) * (q + 1)) := by
  have ha : q * (q + 1) - (q - 1) = q * q + 1 := by
    rw [Int.mul_add, Int.mul_one]
    omega
  have hb : q * (q + 1) + (q + 1) = (q + 1) * (q + 1) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  rw [ha, hb]

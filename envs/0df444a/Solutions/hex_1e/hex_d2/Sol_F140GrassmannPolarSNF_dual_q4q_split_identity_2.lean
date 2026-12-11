-- Prove2me | solution 2 for F140GrassmannPolarSNF.dual_q4q_split_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:20:03.549884+00:00
-- url     : https://prove2.me/submissions/e98aeef1-4cd2-4ec3-b445-d4d9614ce595

theorem solution (q : Int) :
    q * (q * q + 1) - 2 * (q * q) = q * (q - 1) * (q - 1) := by
  have ha : q * (q - 1) = q * q - q := by rw [Int.mul_sub, Int.mul_one]
  have h1 : (q * q - q) * (q - 1) = q * (q * q) - 2 * (q * q) + q := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_assoc]
    omega
  have h2 : q * (q * q + 1) = q * (q * q) + q := by rw [Int.mul_add, Int.mul_one]
  rw [ha, h1, h2]
  omega

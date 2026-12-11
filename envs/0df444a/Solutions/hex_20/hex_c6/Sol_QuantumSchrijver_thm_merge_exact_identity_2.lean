-- Prove2me | solution 2 for QuantumSchrijver.thm_merge_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:42:41.835434+00:00
-- url     : https://prove2.me/submissions/07db67eb-7f05-4778-a1ac-68ad36633965

theorem solution (a b R S : Int) :
    (S - a) * (S - b) * R - S * (S - (a + b)) * R = a * b * R := by
  have h1 : (S - a) * (S - b) - S * (S - (a + b)) = a * b := by
    have ha : (S - a) * (S - b) = S * S - S * b - a * S + a * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hb : S * (S - (a + b)) = S * S - S * a - S * b := by
      rw [Int.mul_sub, Int.mul_add]; omega
    have hc : a * S = S * a := Int.mul_comm a S
    omega
  rw [← Int.sub_mul, h1]

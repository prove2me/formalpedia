-- Prove2me | solution 1 for SignlessIncidenceSNFCore.turan_q_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:04:31.059313+00:00
-- url     : https://prove2.me/submissions/f873cf15-fd1e-4fce-9368-83a54f34cf18

theorem solution (a m : Nat) (ha : 3 ≤ a) (hm : 2 ≤ m) :
    (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m := by
  have hm2 : m = (m - 2) + 2 := by omega
  have h1 : a * m = a * (m - 2) + a * 2 := by
    calc
      a * m = a * ((m - 2) + 2) := by rw [← hm2]
      _ = a * (m - 2) + a * 2 := Nat.mul_add a (m - 2) 2
  rw [h1]
  omega
